// Docs: "each active `Subscription` receives its own copy of every accepted
// message". #8819 fixed the loss of messages by an interrupted
// `Queue.takeBetween`, which leaves them in the queue until there are enough.
// Here: `PubSub.takeBetween` takes the messages that are there and keeps them
// while it waits for the rest. When it times out, nobody receives them.
import * as Effect from "effect/Effect"
import * as PubSub from "effect/PubSub"
import * as Queue from "effect/Queue"

const [received, queued] = await Effect.runPromise(Effect.scoped(Effect.gen(function*() {
  const pubsub = yield* PubSub.unbounded<number>()
  const subscription = yield* PubSub.subscribe(pubsub)
  yield* PubSub.publish(pubsub, 1)
  yield* Effect.timeoutOption(PubSub.takeBetween(subscription, 2, 3), 10)
  yield* PubSub.publish(pubsub, 2)

  const queue = yield* Queue.unbounded<number>()
  yield* Queue.offer(queue, 1)
  yield* Effect.timeoutOption(Queue.takeBetween(queue, 2, 3), 10)
  yield* Queue.offer(queue, 2)
  return [yield* PubSub.takeUpTo(subscription, 3), yield* Queue.takeAll(queue)]
})))

console.log("published [1,2], received", JSON.stringify(received), "and a Queue gives", JSON.stringify(queued))
process.exitCode = received.length === 2 ? 0 : 1
