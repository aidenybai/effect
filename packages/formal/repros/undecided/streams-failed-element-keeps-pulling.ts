// With `concurrency: 2`, Stream.mapEffect({ unordered: true }) and Stream.flatMap should stop once an
// element fails: the stream has failed, and nothing it still produces can be seen. While the consumer
// is busy, both keep pulling the source and run the effect or the inner stream of every element that
// is left, because the workers ignore that Queue.offer returns false on the failed queue. The ordered
// mapEffect stops at once, and so does effect 3.x.
import * as Effect from "effect/Effect"
import * as Stream from "effect/Stream"

const countStarted = async (
  operator: (f: (n: number) => Effect.Effect<number, string>) => (self: Stream.Stream<number>) => Stream.Stream<
    number,
    string
  >
) => {
  let started = 0
  const self = Stream.range(1, 1000).pipe(Stream.rechunk(1), Stream.tap(() => Effect.yieldNow))
  await Effect.runPromiseExit(
    self.pipe(
      operator((n) => {
        started++
        return n === 2 ? Effect.fail("boom") : Effect.succeed(n)
      }),
      Stream.runForEach(() => Effect.sleep(50))
    )
  )
  return started
}

const started = {
  ordered: await countStarted((f) => Stream.mapEffect(f, { concurrency: 2 })),
  unordered: await countStarted((f) => Stream.mapEffect(f, { concurrency: 2, unordered: true })),
  flatMap: await countStarted((f) => Stream.flatMap((n) => Stream.fromEffect(f(n)), { concurrency: 2 }))
}
console.log(started)
process.exit(started.unordered > 10 || started.flatMap > 10 ? 1 : 0)
