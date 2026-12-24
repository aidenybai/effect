// The fiber of 3 is suspended first, then 4. A take admits 3 and resumes its
// fiber, which publishes 5 into the second free slot before 4 gets it, so the
// subscriber receives 5 before 4. The docs of PubSub promise no order between
// publishers. Those of Queue do: repros/bugs/concurrency-queue-offer-overtakes.ts.
import * as Effect from "effect/Effect"
import * as PubSub from "effect/PubSub"

const received = await Effect.runPromise(Effect.scoped(Effect.gen(function*() {
  const pubsub = yield* PubSub.bounded<number>(2)
  const subscription = yield* PubSub.subscribe(pubsub)
  yield* PubSub.publishAll(pubsub, [1, 2])
  const publishTwice = Effect.andThen(PubSub.publish(pubsub, 3), PubSub.publish(pubsub, 5))
  yield* Effect.forkChild(publishTwice, { startImmediately: true })
  yield* Effect.forkChild(PubSub.publish(pubsub, 4), { startImmediately: true })
  const take = PubSub.takeUpTo(subscription, 2)
  return [...yield* take, ...yield* take, ...yield* take]
})))

console.log("published [1,2,3,4,5], received", JSON.stringify(received))
process.exitCode = received.indexOf(4) < received.indexOf(5) ? 0 : 1
