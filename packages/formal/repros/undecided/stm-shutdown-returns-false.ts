// `Queue.shutdown` documents that it "returns `true` when the queue is shut down by this call". `TxQueue.shutdown` returns
// a boolean too, and doesn't document it.
// Here: a queue has ended but still holds a message. `TxQueue.shutdown` discards the message and completes the queue, but
// returns `false`, where `Queue.shutdown` returns `true`.
import type * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Queue from "effect/Queue"
import * as TxQueue from "effect/TxQueue"

const result = await Effect.runPromise(Effect.gen(function*() {
  const plain = yield* Queue.unbounded<number, Cause.Done>()
  yield* Queue.offer(plain, 1)
  yield* Queue.end(plain)
  const tx = yield* TxQueue.unbounded<number, Cause.Done>()
  yield* TxQueue.offer(tx, 1)
  yield* TxQueue.end(tx)
  return {
    "Queue.shutdown": yield* Queue.shutdown(plain),
    "TxQueue.isDone before": yield* TxQueue.isDone(tx),
    "TxQueue.shutdown": yield* TxQueue.shutdown(tx),
    "TxQueue.isDone after": yield* TxQueue.isDone(tx)
  }
}))
console.log(result)
process.exitCode = result["TxQueue.shutdown"] === result["Queue.shutdown"] ? 0 : 1
