// While `ScopedRef.set` waits for the finalizers of the old value, `get` still
// returns that value, although it is already released and the new one is ready.
// The docs say that `get` reads "the value currently stored", and nothing about
// a `set` that is running.
import * as Effect from "effect/Effect"
import * as ScopedRef from "effect/ScopedRef"

const connect = (name: string) =>
  Effect.acquireRelease(
    Effect.sync(() => ({ name, isOpen: true })),
    (connection) =>
      Effect.andThen(
        Effect.sync(() => {
          connection.isOpen = false
        }),
        Effect.sleep(10)
      )
  )

const seen = await Effect.runPromise(Effect.scoped(Effect.gen(function*() {
  const ref = yield* ScopedRef.fromAcquire(connect("old"))
  yield* Effect.forkChild(ScopedRef.set(ref, connect("new")), { startImmediately: true })
  return yield* ScopedRef.get(ref)
})))

console.log("get during a set:", seen)
process.exitCode = seen.isOpen ? 0 : 1
