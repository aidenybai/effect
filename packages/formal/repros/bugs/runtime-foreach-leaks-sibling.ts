// `Effect.all` and `Effect.forEach` promise that a failure interrupts the effects that have started,
// and that the returned effect waits for them. When an item makes an earlier one fail during its own
// first step and then succeeds, its success overwrites the recorded failure, so the loop goes on and
// starts the rest. The returned effect has failed already, and nothing interrupts or awaits them.
import * as Deferred from "effect/Deferred"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"

const program = Effect.gen(function*() {
  const ready = yield* Deferred.make<void>()
  let leaked = false
  const exit = yield* Effect.exit(Effect.all([
    Effect.andThen(Deferred.await(ready), Effect.fail("boom")),
    Deferred.succeed(ready, undefined),
    Effect.andThen(
      Effect.sleep("10 millis"),
      Effect.sync(() => {
        leaked = true
      })
    )
  ], { concurrency: "unbounded" }))
  yield* Effect.sleep("50 millis")
  return { failed: Exit.isFailure(exit), leaked }
})

const { failed, leaked } = await Effect.runPromise(program)
console.log(`all failed: ${failed}. The third effect ran to its end afterwards: ${leaked}, expected false`)
process.exitCode = failed && !leaked ? 0 : 1
