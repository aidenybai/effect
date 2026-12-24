// When the predicate of Stream.filterEffect fails, the elements that it accepted earlier in the same chunk
// are lost. With one element per chunk they are emitted, so the result depends on how the source is
// chunked. The docs don't say which is meant. Effect 3.x emits them.
import * as Effect from "effect/Effect"
import * as Stream from "effect/Stream"

const collect = async (chunkSize: number) => {
  const seen: Array<number> = []
  await Effect.runPromiseExit(
    Stream.make(1, 2, 3).pipe(
      Stream.rechunk(chunkSize),
      Stream.filterEffect((n) => n === 3 ? Effect.fail("boom") : Effect.succeed(true)),
      Stream.runForEach((n) => Effect.sync(() => seen.push(n)))
    )
  )
  return seen
}

const single = await collect(1)
const whole = await collect(3)
console.log({ single, whole })
process.exit(single.length === whole.length ? 0 : 1)
