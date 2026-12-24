// Docs of `sliding`: "add new messages and drop old messages if the `PubSub` is
// at capacity".
// Here: the PubSub holds one message out of two when `publishAll` drops it.
// `publishAll` fills the buffer, hands the first message to the waiting
// subscriber, and then drops the oldest message for the surplus without
// checking for the room that the hand-over made.
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as PubSub from "effect/PubSub"

const received = await Effect.runPromise(Effect.scoped(Effect.gen(function*() {
  const pubsub = yield* PubSub.sliding<number>(2)
  const subscription = yield* PubSub.subscribe(pubsub)
  const taker = yield* Effect.forkChild(PubSub.take(subscription), { startImmediately: true })
  yield* PubSub.publishAll(pubsub, [1, 2, 3])
  return [yield* Fiber.join(taker), ...yield* PubSub.takeAll(subscription)]
})))

console.log("published [1,2,3] with capacity 2 and a waiting subscriber, received", JSON.stringify(received))
process.exitCode = JSON.stringify(received) === "[1,2,3]" ? 0 : 1
