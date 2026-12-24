// `TxSemaphore.acquireN` documents that "a non-positive `n` dies with a defect".
// Here: `NaN` isn't positive, but it doesn't die. The semaphore has `NaN` permits from then on: `acquire` lets everybody
// in, and `tryAcquire` nobody. No doc names `NaN`.
import * as Effect from "effect/Effect"
import * as TxSemaphore from "effect/TxSemaphore"

const countHolders = (n: number) =>
  Effect.runPromise(Effect.gen(function*() {
    const semaphore = yield* TxSemaphore.make(1)
    yield* Effect.exit(TxSemaphore.acquireN(semaphore, n))
    let holders = 0
    const acquire = Effect.andThen(TxSemaphore.acquire(semaphore), Effect.sync(() => holders++))
    for (let i = 0; i < 3; i++) yield* Effect.forkChild(acquire)
    yield* Effect.sleep("50 millis")
    return { holders, tryAcquire: yield* TxSemaphore.tryAcquire(semaphore) }
  }))

const found = { "acquireN(-1)": await countHolders(-1), "acquireN(NaN)": await countHolders(NaN) }
console.log("three fibers acquire the only permit after", found)
process.exitCode = found["acquireN(NaN)"].holders > 1 ? 1 : 0
