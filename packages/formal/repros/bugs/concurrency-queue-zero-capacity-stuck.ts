// Docs of `offer`: "Even a zero-capacity queue can hand a message to a waiting
// taker."
// Here: a taker waits and a message is on offer, and neither ever completes.
// `offerAll` hands over as many messages as there are waiting takers. A third
// taker takes one of them before the wake-up runs, so the second waiting taker
// finds the buffer empty, and nothing matches it with the pending offer.
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Queue from "effect/Queue"

const now = { startImmediately: true }
const result = await Effect.runPromise(Effect.gen(function*() {
  const queue = yield* Queue.bounded<number>(0)
  const first = yield* Effect.forkChild(Queue.take(queue), now)
  const second = yield* Effect.forkChild(Queue.take(queue), now)
  const producer = yield* Effect.forkChild(Queue.offerAll(queue, [1, 2, 3]), now)
  const third = yield* Effect.forkChild(Queue.take(queue), now)
  yield* Effect.sleep(50)
  const waiting = [first, second, third].filter((fiber) => fiber.pollUnsafe() === undefined).length
  const offering = producer.pollUnsafe() === undefined
  yield* Fiber.interruptAll([first, second, third, producer])
  return { waiting, offering }
}))

console.log(`${result.waiting} taker(s) still wait, offerAll ${result.offering ? "still waits" : "is done"}`)
process.exitCode = result.waiting > 0 && result.offering ? 1 : 0
