// `Effect.forEach` with bounded concurrency promises one run per element, and at most `concurrency`
// at once. When an item completes another item that is in flight during its own first step, that
// item's observer refills the pool while the outer refill hasn't moved its index yet, so the same
// element runs twice and three run at once. Here item 2 completes the Deferred that item 1 awaits.
import * as Deferred from "effect/Deferred"
import * as Effect from "effect/Effect"

const program = Effect.gen(function*() {
  const ready = yield* Deferred.make<void>()
  const runs: Array<number> = []
  let running = 0
  let most = 0
  yield* Effect.forEach([0, 1, 2, 3], (item) =>
    Effect.suspend(() => {
      runs.push(item)
      most = Math.max(most, ++running)
      return item === 1
        ? Deferred.await(ready)
        : item === 2
        ? Effect.andThen(Deferred.succeed(ready, undefined), Effect.yieldNow)
        : Effect.yieldNow
    }).pipe(Effect.ensuring(Effect.sync(() => running--))), { concurrency: 2 })
  return { runs, most }
})

const { most, runs } = await Effect.runPromise(program)
console.log(`runs ${runs.join(", ")}: expected each of 0 to 3 once. At most ${most} at once: expected 2`)
process.exitCode = runs.length === 4 && most <= 2 ? 0 : 1
