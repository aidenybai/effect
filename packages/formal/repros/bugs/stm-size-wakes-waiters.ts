// "Commits wake the waiters of refs they write, not refs they read" (the test of that name in Effect.test.ts, with the
// message "reading a ref should not wake its waiters", and #8452). `TransactionMeta.written` is documented as "true
// when this transaction has updated that ref".
// Here: `TxChunk.size`, `isEmpty` and `isNonEmpty`, and so `TxQueue.size`, `isEmpty` and `isFull`, read with
// `TxRef.modify`. The journal then has the ref as written, and each of these reads wakes and reruns every transaction
// that waits for it. `TxChunk.get` doesn't.
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as TxChunk from "effect/TxChunk"
import * as TxQueue from "effect/TxQueue"

const runs = await Effect.runPromise(Effect.gen(function*() {
  const queue = yield* TxQueue.unbounded<number>()
  let runs = 0
  const taker = yield* Effect.forkChild(Effect.tx(Effect.suspend(() => {
    runs++
    return TxQueue.take(queue)
  })))
  const countRuns = Effect.fnUntraced(function*(read: Effect.Effect<unknown>) {
    const before = runs
    yield* read
    yield* Effect.yieldNow
    yield* Effect.yieldNow
    return runs - before
  })
  yield* Effect.yieldNow
  const result = {
    "TxChunk.get": yield* countRuns(TxChunk.get(queue.items)),
    "TxChunk.size": yield* countRuns(TxChunk.size(queue.items)),
    "TxQueue.size": yield* countRuns(TxQueue.size(queue)),
    "TxQueue.isEmpty": yield* countRuns(TxQueue.isEmpty(queue))
  }
  yield* Fiber.interrupt(taker)
  return result
}))
console.log("runs of a waiting TxQueue.take after each read:", runs)
process.exitCode = Object.values(runs).every((count) => count === 0) ? 0 : 1
