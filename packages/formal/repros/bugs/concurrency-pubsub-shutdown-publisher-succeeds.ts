// Docs of `shutdown`: "Shuts down the PubSub, interrupting suspended publishers
// and subscribers."
// Here: a suspended publisher succeeds with `true` ("accepted") at shutdown,
// and no subscriber can ever receive its message. Shutdown unsubscribes
// everyone first, which makes room and admits the publisher, and only then
// interrupts the publishers that are left.
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Fiber from "effect/Fiber"
import * as PubSub from "effect/PubSub"

const [published, taken] = await Effect.runPromise(Effect.scoped(Effect.gen(function*() {
  const pubsub = yield* PubSub.bounded<number>(1)
  const subscription = yield* PubSub.subscribe(pubsub)
  yield* PubSub.publish(pubsub, 1)
  const publisher = yield* Effect.forkChild(PubSub.publish(pubsub, 2), { startImmediately: true })
  yield* PubSub.shutdown(pubsub)
  return [yield* Fiber.await(publisher), yield* Effect.exit(PubSub.take(subscription))] as const
})))

console.log("suspended publisher:", String(published), "take after shutdown:", String(taken))
process.exitCode = Exit.isFailure(published) ? 0 : 1
