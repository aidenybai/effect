// `Effect.all` and `Effect.forEach` promise that after a failure "the returned effect waits for those
// fibers to finish, including their finalizers". When an item makes an earlier one fail during its own
// first step, the item isn't in the set of fibers yet, so the failure is returned at once and the
// finalizer of the item is still running.
import * as Deferred from "effect/Deferred"
import * as Effect from "effect/Effect"

const program = Effect.gen(function*() {
  const ready = yield* Deferred.make<void>()
  const events: Array<string> = []
  yield* Effect.exit(Effect.all([
    Effect.andThen(Deferred.await(ready), Effect.fail("boom")),
    Effect.acquireUseRelease(
      Effect.sync(() => events.push("acquired")),
      () => Effect.andThen(Deferred.succeed(ready, undefined), Effect.never),
      () => Effect.andThen(Effect.sleep("10 millis"), Effect.sync(() => events.push("released")))
    )
  ], { concurrency: "unbounded" }))
  events.push("all returned")
  yield* Effect.sleep("50 millis")
  return events
})

const events = await Effect.runPromise(program)
console.log(`${events.join(", ")}: expected acquired, released, all returned`)
process.exitCode = events.indexOf("released") < events.indexOf("all returned") ? 0 : 1
