// `TxQueue.offerAll` documents that "bounded queues retry while full".
// Here: a batch with more messages than the capacity waits forever, although a consumer takes all the time. The batch is
// one transaction, so nobody sees its first messages and nobody can make room for the last. The same holds for
// `TxPubSub.publishAll`. `Queue.offerAll` and `PubSub.publishAll` hand such a batch over piece by piece. Nothing
// documents the limit, as `TxSemaphore.acquireN` does for its own.
import * as Effect from "effect/Effect"
import * as TxPubSub from "effect/TxPubSub"
import * as TxQueue from "effect/TxQueue"

const isStuck = Effect.fnUntraced(function*(batch: Effect.Effect<unknown>, queue: TxQueue.TxQueue<number>) {
  yield* Effect.forkChild(Effect.forever(TxQueue.take(queue)))
  const fiber = yield* Effect.forkChild(batch)
  yield* Effect.sleep("100 millis")
  return fiber.pollUnsafe() === undefined
})

const stuck = await Effect.runPromise(Effect.scoped(Effect.gen(function*() {
  const queue = yield* TxQueue.bounded<number>(1)
  const pubsub = yield* TxPubSub.bounded<number>(1)
  const subscription = yield* TxPubSub.subscribe(pubsub)
  return {
    offerAll: yield* isStuck(TxQueue.offerAll(queue, [1, 2]), queue),
    publishAll: yield* isStuck(TxPubSub.publishAll(pubsub, [1, 2]), subscription)
  }
})))
console.log("waits forever beside a consumer:", stuck)
process.exitCode = stuck.offerAll || stuck.publishAll ? 1 : 0
