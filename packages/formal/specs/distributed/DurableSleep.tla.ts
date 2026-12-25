// @heap 10000
// @timeout 300
// @mutant workflow/DurableQueue.ts :: } as any, { id }).pipe( => } as any, { id: id + ((globalThis as any).offers = ((globalThis as any).offers ?? 0) + 1) }).pipe(
// @mutant workflow/WorkflowEngine.ts :: Effect.delay(options.clock.duration) => Effect.delay(0)
// It comes first, because Effect makes its decoders when its modules load.
import { asciiDecoder } from "./ascii.ts"

import * as Context from "effect/Context"
import * as Digest from "effect/crypto/Digest"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Logger from "effect/Logger"
import * as PersistedQueue from "effect/persistence/PersistedQueue"
import * as Schema from "effect/Schema"
import * as Scope from "effect/Scope"
import * as DurableClock from "effect/workflow/DurableClock"
import * as DurableQueue from "effect/workflow/DurableQueue"
import * as Workflow from "effect/workflow/Workflow"
import * as WorkflowEngine from "effect/workflow/WorkflowEngine"
import { World } from "../../src/World.ts"
import { build } from "./build.ts"

// A workflow sleeps on a durable clock and then hands a job to a durable queue. An operator can resume it at any
// moment, so it replays while it waits for the clock or for the job.

const world = new World()
if (TextDecoder as unknown !== asciiDecoder) throw new Error("the decoder of the host is still there")
Math.random = () => 0.5
// The digest names the job. The text itself is as good a name, and unlike a digest of the host it comes at once.
Object.assign(Digest.sha256, { implementation: (bytes: Uint8Array) => bytes })
const duration = 1000
let jobs = 0
let wokeTooEarly = false
let runs = 0

const Jobs = DurableQueue.make({
  name: "Jobs",
  payload: { id: Schema.String },
  idempotencyKey: (payload) => payload.id,
  success: Schema.Number
})
const Sleeper = Workflow.make("Sleeper", {
  payload: { id: Schema.String },
  idempotencyKey: (payload) => payload.id,
  success: Schema.Number
})
const services = build(
  world,
  Layer.buildWithScope(
    Layer.mergeAll(
      Sleeper.toLayer(() =>
        Effect.gen(function*() {
          runs++
          yield* DurableClock.sleep({ name: "nap", duration, inMemoryThreshold: 0 })
          if (world.now < duration) wokeTooEarly = true
          return yield* DurableQueue.process(Jobs, { id: "job" })
        })
      ),
      DurableQueue.worker(Jobs, () => Effect.map(Effect.yieldNow, () => ++jobs))
    ).pipe(
      Layer.provideMerge(WorkflowEngine.layerMemory),
      Layer.provideMerge(PersistedQueue.layer),
      Layer.provide(PersistedQueue.layerStoreMemory),
      // The console of the host isn't part of the model.
      Layer.provideMerge(Logger.layer([]))
    ),
    Scope.makeUnsafe()
  )
)
const engine = Context.get(services, WorkflowEngine.WorkflowEngine)
const caller: Fiber.Fiber<number, unknown> = world.fork(
  engine.execute(Sleeper, { executionId: "sleeper", payload: { id: "sleeper" } })
)
let resumes = 0

export const resume = () => {
  if (resumes === 1) return
  resumes++
  world.fork(engine.resume(Sleeper, "sleeper"))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

/** @fair */
export const timer = () => {
  if (world.tasks.length === 0) world.runTimer()
}

/** The workflow goes on only after the clock's time has passed, however often it replays. */
export const sleepsLongEnough = () => !wokeTooEarly

/** The queue runs the job once, although every replay offers it. */
export const jobOnce = () => jobs <= 1

export const result = () => {
  const exit = caller.pollUnsafe()
  return exit === undefined || (exit._tag === "Success" && exit.value === 1)
}

/** @eventually */
export const finishes = () => caller.pollUnsafe() !== undefined
