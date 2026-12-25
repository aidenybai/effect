// Docs: "each active `Subscription` receives its own copy of every accepted
// message". #8449 ("Fix PubSub losing a message ... when a waiter is
// interrupted") and #8819 (the same for `Queue.take`) treat this loss as a bug.
// Here: `PubSub.take` removes the message in one fiber step and returns it in
// the next. An interruption between the two loses the message. Either the
// scheduler yields there, or the take resumes a suspended publisher which
// interrupts the taker.
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Fiber from "effect/Fiber"
import * as Latch from "effect/Latch"
import * as PubSub from "effect/PubSub"

const lostAtYield = await Effect.runPromise(Effect.scoped(Effect.gen(function*() {
  const lost: Array<number> = []
  for (let steps = 1000; steps < 1040; steps++) {
    const pubsub = yield* PubSub.unbounded<string>()
    const subscription = yield* PubSub.subscribe(pubsub)
    yield* PubSub.publish(pubsub, "message")
    let take = PubSub.take(subscription)
    for (let i = 0; i < steps; i++) take = Effect.andThen(Effect.void, take)
    const taker = yield* Effect.forkChild(take, { startImmediately: true })
    yield* Fiber.interrupt(taker)
    const left = yield* PubSub.takeUpTo(subscription, 1)
    if (Exit.isFailure(yield* Fiber.await(taker)) && left.length === 0) lost.push(steps)
  }
  return lost
})))

const seen = await Effect.runPromise(Effect.scoped(Effect.gen(function*() {
  const pubsub = yield* PubSub.bounded<number>(1)
  const subscription = yield* PubSub.subscribe(pubsub)
  const latch = yield* Latch.make()
  yield* PubSub.publish(pubsub, 1)
  const taker = yield* Effect.forkChild(Effect.andThen(latch.await, PubSub.take(subscription)), {
    startImmediately: true
  })
  yield* Effect.forkChild(Effect.andThen(PubSub.publish(pubsub, 2), Fiber.interrupt(taker)), {
    startImmediately: true
  })
  yield* latch.open
  const exit = yield* Fiber.await(taker)
  return [...(Exit.isSuccess(exit) ? [exit.value] : []), ...yield* PubSub.takeUpTo(subscription, 2)]
})))

console.log("lost at the yield after this many steps:", JSON.stringify(lostAtYield))
console.log("published [1,2], taken or still buffered", JSON.stringify(seen))
process.exitCode = lostAtYield.length === 0 && seen.length === 2 ? 0 : 1
