// Stream.zipLatest: "emitting each new element with the latest value from the other stream". When one
// side does about 2,000 steps for an element, a pair with an older element can come after a pair with a
// newer one, here [2, 2] after [2, 3], and it can be the last pair, so the consumer keeps a stale value.
// zipLatestAll makes a pair, and then Channel.mergeAll yields before it offers the pair to its queue. If
// the side also uses up its MaxOpsBeforeYield in between, it yields twice, and the other side makes and
// offers a newer pair first. Uses the default scheduler. In effect 3.x the same program shows no such
// pair.
import * as Effect from "effect/Effect"
import * as Stream from "effect/Stream"

const steps = (count: number) =>
  Effect.forEach(Array.from({ length: count }), () => Effect.sync(() => {}), { discard: true })

let stale = 0
for (let count = 1900; count < 2100; count++) {
  const left = Stream.make(1, 2).pipe(Stream.rechunk(1), Stream.mapEffect((n) => Effect.as(steps(count), n)))
  const right = Stream.make(1, 2, 3).pipe(Stream.rechunk(1))
  const pairs = await Effect.runPromise(Stream.runCollect(Stream.zipLatest(left, right)))
  const isStale = pairs.some(([l, r], index) => index > 0 && (l < pairs[index - 1][0] || r < pairs[index - 1][1]))
  if (isStale) {
    stale++
    console.log(`${count} steps:`, JSON.stringify(pairs))
  }
}
console.log(stale === 0 ? "every pair has the latest values" : `${stale} runs went back to an older value`)
process.exit(stale === 0 ? 0 : 1)
