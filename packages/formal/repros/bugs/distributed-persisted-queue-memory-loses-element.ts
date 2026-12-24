// The docs of `PersistedQueue` say "Delivery is at-least-once", and a test ("interrupt") checks that an interrupted
// `take` puts the element back. With `PersistedQueue.layerStoreMemory` an interrupted `take` can lose the element:
// the store marks it "processing" and removes it from `pending`, and only then runs `Effect.addFinalizer`, in an
// interruptible region. When the fiber yields between the two (its operation budget runs out) and is interrupted
// there, no finalizer exists and the element stays "processing" for ever. No later `take` gets it, and an offer with
// the same id is ignored. The Redis store does this in `Effect.uninterruptibleMask`.
//
// This tries each number of steps before `take`, on the default scheduler.
// Run: node repros/bugs/distributed-persisted-queue-memory-loses-element.ts
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Option from "effect/Option"
import * as PersistedQueue from "effect/persistence/PersistedQueue"
import * as Schema from "effect/Schema"

const layer = PersistedQueue.layer.pipe(Layer.provide(PersistedQueue.layerStoreMemory))

const attempt = (steps: number) =>
  Effect.gen(function*() {
    const queue = yield* PersistedQueue.make({ name: "jobs", schema: Schema.String })
    yield* queue.offer("job")
    let handled = false
    const taker = yield* Effect.forkChild(Effect.gen(function*() {
      for (let i = 0; i < steps; i++) yield* Effect.sync(() => i)
      yield* queue.take(() =>
        Effect.sync(() => {
          handled = true
        })
      )
    }))
    yield* Fiber.await(yield* Effect.forkChild(Fiber.interrupt(taker)))
    if (handled) return "handled"
    const again = yield* queue.take(Effect.succeed).pipe(Effect.timeoutOption("50 millis"))
    return Option.isSome(again) ? "redelivered" : "lost"
  }).pipe(Effect.provide(layer))

const lost: Array<number> = []
for (let steps = 1900; steps < 2060; steps++) {
  if ((await Effect.runPromise(attempt(steps))) === "lost") lost.push(steps)
}
if (lost.length > 0) {
  console.log(`BUG: the element was neither handled nor redelivered after ${lost.join(", ")} steps`)
  process.exit(1)
}
console.log("ok: every element was handled or redelivered")
