// @heap 10000
// @timeout 300
// @mutant workflow/WorkflowEngine.ts :: state.resumeRequested = mode === "explicit" ? mode : requested ?? mode => return
// @mutant workflow/WorkflowEngine.ts :: Effect.ensuring(Effect.withFiber(wakeParents)) => Effect.asVoid
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Schema from "effect/Schema"
import * as Scope from "effect/Scope"
import * as DurableDeferred from "effect/workflow/DurableDeferred"
import * as Workflow from "effect/workflow/Workflow"
import * as WorkflowEngine from "effect/workflow/WorkflowEngine"
import { World } from "../../src/World.ts"
import { build } from "./build.ts"

// A parent waits for a child workflow, and the child for a deferred. The child can end while the parent's run is still
// suspending, so the engine has to remember the wake.

const world = new World()
let childRuns = 0
let childDone = false
let parentResults = 0

const Go = DurableDeferred.make("Go", { success: Schema.Number })
const Child = Workflow.make("Child", {
  payload: { id: Schema.String },
  idempotencyKey: (payload) => payload.id,
  success: Schema.Number
})
const Parent = Workflow.make("Parent", {
  payload: { id: Schema.String },
  idempotencyKey: (payload) => payload.id,
  success: Schema.Number
})
const services = build(
  world,
  Layer.buildWithScope(
    Layer.mergeAll(
      Child.toLayer(() =>
        Effect.gen(function*() {
          const value = yield* DurableDeferred.await(Go)
          childRuns++
          childDone = true
          return value
        })
      ),
      Parent.toLayer(() =>
        Effect.gen(function*() {
          const engine = yield* WorkflowEngine.WorkflowEngine
          const value = yield* engine.execute(Child, { executionId: "child", payload: { id: "child" } }).pipe(
            Effect.ensuring(Effect.yieldNow)
          )
          parentResults++
          return value
        })
      )
    ).pipe(Layer.provideMerge(WorkflowEngine.layerMemory)),
    Scope.makeUnsafe()
  )
)
const engine = Context.get(services, WorkflowEngine.WorkflowEngine)

const callers: Array<Fiber.Fiber<number, unknown>> = []
let hasSignal = false

/** @fair */
export const execute = () => {
  if (callers.length > 0) return
  callers.push(world.fork(engine.execute(Parent, { executionId: "parent", payload: { id: "parent" } })))
}

/** @fair */
export const signal = () => {
  if (hasSignal || callers.length === 0) return
  hasSignal = true
  world.fork(engine.deferredDone(Go, {
    workflowName: "Child",
    executionId: "child",
    deferredName: "Go",
    exit: Exit.succeed(1)
  }))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** The child completes once, however often the parent replays. */
export const childOnce = () => childRuns <= 1

/** The parent goes on only with the result of its child. */
export const parentWaits = () => parentResults === 0 || childDone

export const parentOnce = () => parentResults <= 1

export const result = () => {
  if (callers.length === 0) return true
  const exit = callers[0].pollUnsafe()
  return exit === undefined || (Exit.isSuccess(exit) && exit.value === 1)
}

/** @eventually */
export const finishes = () => callers.length === 1 && callers[0].pollUnsafe() !== undefined
