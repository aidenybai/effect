// `TxQueue.sliding` makes a queue "with the specified capacity".
// Here: one of capacity 0 holds one message. `TxQueue.dropping(0)` holds none, and neither does `Queue.sliding(0)`. No doc
// says what a capacity of 0 means.
import * as Effect from "effect/Effect"
import * as Queue from "effect/Queue"
import * as TxQueue from "effect/TxQueue"

const sizes = await Effect.runPromise(Effect.gen(function*() {
  const plain = yield* Queue.sliding<number>(0)
  yield* Queue.offer(plain, 1)
  const dropping = yield* TxQueue.dropping<number>(0)
  yield* TxQueue.offer(dropping, 1)
  const sliding = yield* TxQueue.sliding<number>(0)
  yield* TxQueue.offer(sliding, 1)
  return {
    "Queue.sliding(0)": yield* Queue.size(plain),
    "TxQueue.dropping(0)": yield* TxQueue.size(dropping),
    "TxQueue.sliding(0)": yield* TxQueue.size(sliding)
  }
}))
console.log("messages held:", sizes)
process.exitCode = sizes["TxQueue.sliding(0)"] === 0 ? 0 : 1
