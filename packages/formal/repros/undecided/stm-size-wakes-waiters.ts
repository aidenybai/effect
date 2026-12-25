// A transaction that only reads refs wakes nobody: "commits wake the waiters of refs they write, not refs they read" (a
// test in Effect.test.ts, with `TxRef.get`).
// Here: `TxChunk.size`, `isEmpty` and `isNonEmpty`, and so `TxQueue.size`, `isEmpty` and `isFull`, read with
// `TxRef.modify`, which counts as a write. Each of these reads wakes and reruns every transaction that waits for the
// ref. `TxChunk.get` doesn't. The results are right; no doc says that these functions only read.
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
