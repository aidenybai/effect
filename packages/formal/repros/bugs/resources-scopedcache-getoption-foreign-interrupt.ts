// `ScopedCache.getOption`: "If an entry exists, the effect waits for its cached
// result and returns `Option.some(value)` on success, or fails with the cached
// lookup error." It finds the entry in one step and counts itself as a caller of the
// lookup in a later one. When the fiber yields in between and the last counted
// caller is interrupted, the lookup is interrupted too, and `getOption` ends
// with an interrupt although nobody interrupted its fiber. `get` counts itself
// in the same step and is not affected (#8396: "Keep scoped cache lookups alive
// while callers remain").
//
// Default scheduler and default operation budget: the fiber does some work
// first, so that its 2048th operation falls between the two steps.
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as ScopedCache from "effect/ScopedCache"

const attempt = (work: number, maps: number) =>
  Effect.scoped(Effect.gen(function*() {
    const cache = yield* ScopedCache.make({
      capacity: 10,
      lookup: (_: string) => Effect.as(Effect.sleep(1), "value")
    })
    const first = yield* Effect.forkChild(ScopedCache.get(cache, "key"), { startImmediately: true })
    const second = yield* Effect.forkChild(
      Effect.gen(function*() {
        for (let i = 0; i < work; i++) yield* Effect.sync(() => i)
        for (let i = 0; i < maps; i++) yield* Effect.map(Effect.void, () => i)
        return yield* ScopedCache.getOption(cache, "key")
      }),
      { startImmediately: true }
    )
    yield* Fiber.interrupt(first)
    return yield* Fiber.await(second)
  }))

const found: Array<string> = []
for (let work = 1980; work < 2060; work++) {
  for (const maps of [0, 1, 2]) {
    const exit = await Effect.runPromise(attempt(work, maps))
    if (exit._tag === "Failure" && Cause.hasInterrupts(exit.cause)) found.push(`${work} + ${maps}`)
  }
}
console.log(found)
if (found.length > 0) {
  console.log("BUG: getOption was interrupted by the interruption of another fiber")
  process.exitCode = 1
}
