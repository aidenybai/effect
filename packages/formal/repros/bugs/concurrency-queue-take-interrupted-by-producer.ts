// Docs: `Queue` "hands each value to one consumer". Issue #10737 fixed the same
// loss for awaiters: "a waiter cannot interrupt the take before it returns the
// item".
// Here: taking from a full queue resumes the suspended producer inside the take.
// When that producer interrupts the taker, the take fails, and the message it
// had removed reaches nobody.
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Fiber from "effect/Fiber"
import * as Latch from "effect/Latch"
import * as Queue from "effect/Queue"

const seen = await Effect.runPromise(Effect.gen(function*() {
  const queue = yield* Queue.bounded<number>(1)
  const latch = yield* Latch.make()
  yield* Queue.offer(queue, 1)
  const taker = yield* Effect.forkChild(Effect.andThen(latch.await, Queue.take(queue)), { startImmediately: true })
  yield* Effect.forkChild(Effect.andThen(Queue.offer(queue, 2), Fiber.interrupt(taker)), { startImmediately: true })
  yield* latch.open
  const exit = yield* Fiber.await(taker)
  return [...(Exit.isSuccess(exit) ? [exit.value] : []), ...yield* Queue.clear(queue)]
}))

console.log("offered [1,2], taken or still queued", JSON.stringify(seen))
process.exitCode = seen.length === 2 ? 0 : 1
