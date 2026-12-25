// Docs of `end`: "Each subscriber receives the messages already buffered for
// it, then the final message."
// Here: two subscribers wait. Publishing "Hello" resumes the first one inside
// `publish`, and it ends the PubSub. The second subscriber then receives "Bye"
// before "Hello".
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as PubSub from "effect/PubSub"

const received = await Effect.runPromise(Effect.scoped(Effect.gen(function*() {
  const pubsub = yield* PubSub.unbounded<string>()
  const first = yield* PubSub.subscribe(pubsub)
  const second = yield* PubSub.subscribe(pubsub)
  yield* Effect.forkChild(Effect.andThen(PubSub.take(first), PubSub.end(pubsub, "Bye")), { startImmediately: true })
  const taker = yield* Effect.forkChild(PubSub.take(second), { startImmediately: true })
  yield* PubSub.publish(pubsub, "Hello")
  return [yield* Fiber.join(taker), yield* PubSub.take(second)]
})))

console.log("published Hello, ended with Bye, the second subscriber received", JSON.stringify(received))
process.exitCode = received[0] === "Hello" && received[1] === "Bye" ? 0 : 1
