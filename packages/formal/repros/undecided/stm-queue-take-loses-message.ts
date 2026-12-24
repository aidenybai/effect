// `TxQueue.take` "takes the next item from the queue". #8819 made sure that `Queue.take` doesn't lose a message when it is
// "interrupted at a scheduler yield"; no doc or test of `TxQueue` says it.
// Here: a fiber that has used up its budget of operations yields between the commit of the take and its result. An
// interruption that arrives then fails the fiber, and the message is gone from the queue.
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Fiber from "effect/Fiber"
import * as TxQueue from "effect/TxQueue"

const lost = await Effect.runPromise(Effect.gen(function*() {
  let lost = 0
  // The default budget is 2048 operations, so some of these fibers yield inside `take`.
  for (let operations = 1980; operations < 2048; operations++) {
    const queue = yield* TxQueue.unbounded<string>()
    yield* TxQueue.offer(queue, "message")
    const fiber = yield* Effect.forkChild(Effect.gen(function*() {
      for (let i = 0; i < operations; i++) yield* Effect.sync(() => {})
      return yield* TxQueue.take(queue)
    }))
    yield* Effect.yieldNow
    yield* Fiber.interrupt(fiber)
    const exit = yield* Fiber.await(fiber)
    if (Exit.isFailure(exit) && (yield* TxQueue.size(queue)) === 0) lost++
  }
  return lost
}))
console.log("messages lost in 68 interruptions:", lost)
process.exitCode = lost === 0 ? 0 : 1
