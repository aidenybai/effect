// A Pool "releases all acquired values when the pool scope closes" (Pool.ts), and
// the test "finalizer is called for failed allocations" includes failed ones.
// The pool runs the finalizers of a failed acquisition in a fiber forked into
// its scope. `Effect.forkIn` interrupts that fiber before it starts when the
// scope is already closing, so an acquisition that fails while the pool closes
// leaks what it had acquired. Default scheduler, no interruption by the user.
//
// The scope is still busy with the slow release of the first failed
// acquisition when the second acquisition fails.
import * as Effect from "effect/Effect"
import * as Pool from "effect/Pool"

let acquired = 0
let released = 0

const acquire = Effect.acquireRelease(
  Effect.sync(() => ++acquired),
  () => Effect.andThen(Effect.sleep(100), Effect.sync(() => ++released))
).pipe(
  Effect.andThen(Effect.sleep(40)),
  Effect.andThen(Effect.fail("handshake failed"))
)

await Effect.runPromise(Effect.scoped(Effect.gen(function*() {
  const pool = yield* Pool.make({ acquire, size: 1 })
  yield* Effect.exit(Pool.use(pool, Effect.succeed))
  yield* Effect.forkChild(Effect.exit(Pool.use(pool, Effect.succeed)))
  yield* Effect.sleep(10)
})))
await new Promise((resolve) => setTimeout(resolve, 400))

console.log({ acquired, released })
if (released !== acquired) {
  console.log("BUG: a failed acquisition was never released")
  process.exitCode = 1
}
