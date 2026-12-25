// `Sse.decode` promises that "SSE `retry` directives are emitted as `Retry` failures so callers can
// reconnect with the requested delay", and `Retry.lastEventId` is the id to resume from. When more
// events follow the directive in the same chunk, `decode` emits them and then fails with a `Retry`
// that carries the older id. A caller that reconnects from it receives those events twice. If the
// chunk ends after the directive, they are not emitted, so the result depends on the chunks.
import { Effect, Stream } from "effect"
import * as Sse from "effect/encoding/Sse"

const run = async (chunks: ReadonlyArray<string>) => {
  const ids: Array<string | undefined> = []
  const retry = await Stream.fromIterable(chunks).pipe(
    Stream.rechunk(1),
    Stream.pipeThroughChannel(Sse.decode()),
    Stream.runForEach((event) => Effect.sync(() => ids.push(event.id))),
    Effect.flip,
    Effect.runPromise
  )
  return { ids, resumeFrom: Sse.Retry.is(retry) ? retry.lastEventId : retry }
}

const before = "id: 1\ndata: a\n\nretry: 10\n\n"
const after = "id: 2\ndata: b\n\n"
const whole = await run([before + after])
const split = await run([before, after])
console.log("one chunk: ", whole)
console.log("two chunks:", split)
process.exitCode = JSON.stringify(whole) === JSON.stringify(split) ? 0 : 1
