// A zero-capacity queue hands a message over to a taker that waits. A fiber that
// waits in `peek` counts as one too, but takes nothing. The offer succeeds, and
// the queue then holds a message, although nobody took it. The docs don't say
// what `peek` does to a zero-capacity queue.
import * as Effect from "effect/Effect"
import * as Queue from "effect/Queue"

const size = await Effect.runPromise(Effect.gen(function*() {
  const queue = yield* Queue.bounded<number>(0)
  yield* Effect.forkChild(Queue.peek(queue), { startImmediately: true })
  yield* Queue.offer(queue, 1)
  yield* Effect.yieldNow
  return yield* Queue.size(queue)
}))

console.log("capacity 0, messages in the queue:", size)
process.exitCode = size === 0 ? 0 : 1
