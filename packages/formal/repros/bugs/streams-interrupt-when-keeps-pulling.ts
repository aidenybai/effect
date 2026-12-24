// Stream.interruptWhen "interrupts the evaluation of this stream when the provided effect completes"
// and "will also interrupt any in-progress element being pulled from upstream". While the consumer
// is busy with an element, nothing is interrupted: Channel.merge ends its queue, ignores that
// Queue.offer now returns false, and keeps pulling the source and throwing the elements away until
// the consumer pulls again. A stream over a queue loses every message that arrives meanwhile, and a
// source that never suspends keeps the CPU busy. Stream.merge does the same after its halt strategy
// ended it or its other side failed. effect 3.x stops at most one element after the signal.
import * as Deferred from "effect/Deferred"
import * as Effect from "effect/Effect"
import * as Queue from "effect/Queue"
import * as Stream from "effect/Stream"

const program = Effect.gen(function*() {
  const signal = yield* Deferred.make<void>()
  const messages = yield* Queue.unbounded<number>()
  const seen: Array<number> = []
  yield* Queue.offer(messages, 0)
  yield* Stream.fromQueue(messages).pipe(
    Stream.interruptWhen(Deferred.await(signal)),
    Stream.runForEach((message) =>
      Effect.gen(function*() {
        seen.push(message)
        yield* Deferred.succeed(signal, undefined)
        yield* Effect.sleep(10)
        for (let next = 1; next <= 5; next++) {
          yield* Queue.offer(messages, next)
          yield* Effect.sleep(1)
        }
      })
    )
  )
  const left = yield* Queue.clear(messages)
  return { seen, left }
})

const { left, seen } = await Effect.runPromise(program)
// The pull that was in progress when the signal came may take one message with it.
const lost = 6 - seen.length - left.length
console.log({ seen, left, lost })
process.exit(lost > 1 ? 1 : 0)
