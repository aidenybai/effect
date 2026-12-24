// @heap 10000
// @timeout 300
// @mutant workflow/WorkflowEngine.ts :: if (deferredResults.has(id)) return Effect.void => if (false) return Effect.void
// @mutant workflow/WorkflowEngine.ts :: resume(options.executionId, "automatic") => Effect.void
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Schema from "effect/Schema"
import * as Scope from "effect/Scope"
import * as Activity from "effect/workflow/Activity"
import * as DurableDeferred from "effect/workflow/DurableDeferred"
import * as Workflow from "effect/workflow/Workflow"
import * as WorkflowEngine from "effect/workflow/WorkflowEngine"
import { World } from "../../src/World.ts"
import { build } from "./build.ts"

// The scheduler of `World` never ends the slice of a running fiber. When one ends while `execute` starts the run, a
// second caller dies: repros/bugs/distributed-workflow-memory-concurrent-execute.ts

const world = new World()
let executed: ReadonlyArray<string> = []
let undone: ReadonlyArray<string> = []
let isFailing = false

const Go = DurableDeferred.make("Go", { success: Schema.Number })
const step = (name: string) =>
  Activity.make({
    name,
    success: Schema.Number,
    execute: Effect.sync(() => {
      executed = [...executed, name]
      return 1
    })
  }).pipe(Workflow.withCompensation(() =>
    Effect.sync(() => {
      undone = [...undone, name]
    })
  ))
const Order = Workflow.make("Order", {
  payload: { id: Schema.String },
  idempotencyKey: (payload) => payload.id,
  success: Schema.Number,
  error: Schema.String
})
const services = build(
  world,
  Layer.buildWithScope(
    Order.toLayer(() =>
      Effect.gen(function*() {
        yield* step("a")
        // A run that suspends still has to clean up, and the completion can arrive meanwhile.
        const value = yield* DurableDeferred.await(Go).pipe(Effect.ensuring(Effect.yieldNow))
        yield* step("b")
        return isFailing ? yield* Effect.fail("no") : value
      })
    ).pipe(Layer.provideMerge(WorkflowEngine.layerMemory)),
    Scope.makeUnsafe()
  )
)
const engine = Context.get(services, WorkflowEngine.WorkflowEngine)

const callers: Array<Fiber.Fiber<number, unknown>> = []
let scenario: "none" | "signals" | "callers" | "failure" | "interrupt" = "none"
let callerCount = 1
let signals = 0
let isInterrupted = false

/**
 * What happens beside one plain run. One at a time keeps the number of schedules small.
 *
 * @fair
 */
export const choose = (next: "signals" | "callers" | "failure" | "interrupt") => {
  if (scenario !== "none") return
  scenario = next
  isFailing = next === "failure"
  callerCount = next === "callers" ? 2 : 1
}

/** @fair */
export const execute = () => {
  if (scenario === "none" || callers.length === callerCount) return
  callers.push(world.fork(engine.execute(Order, { executionId: "one", payload: { id: "one" } })))
}

/**
 * The deferred is completed with 1, and in one scenario then with 2 as well. The first one wins.
 *
 * @fair
 */
export const signal = () => {
  if (callers.length === 0 || signals === (scenario === "signals" ? 2 : 1)) return
  signals++
  world.fork(engine.deferredDone(Go, {
    workflowName: "Order",
    executionId: "one",
    deferredName: "Go",
    exit: Exit.succeed(signals)
  }))
}

export const interrupt = () => {
  if (scenario !== "interrupt" || isInterrupted || callers.length === 0) return
  isInterrupted = true
  world.fork(engine.interrupt(Order, "one"))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** A recorded activity is not executed again, whatever suspends and replays the run. */
export const eachActivityOnce = () => new Set(executed).size === executed.length

export const waitsForDeferred = () => !executed.includes("b") || signals > 0

/** Compensations run in the reverse order of the activities, and each at most once. */
export const compensatesInReverse = () => undone.every((name, index) => name === executed[executed.length - 1 - index])

const exits = () => callers.map((caller) => caller.pollUnsafe())
const isDone = () =>
  scenario !== "none" && callers.length === callerCount && exits().every((exit) => exit !== undefined)

/** Every caller gets the one result of the execution, and a run that fails is compensated. */
export const oneResult = () =>
  !isDone() || exits().every((exit) =>
    Exit.isSuccess(exit!)
      ? !isFailing && exit.value === 1 && undone.length === 0
      : (isFailing || isInterrupted) && undone.length === executed.length
  )

/** @eventually */
export const finishes = () => isDone()
