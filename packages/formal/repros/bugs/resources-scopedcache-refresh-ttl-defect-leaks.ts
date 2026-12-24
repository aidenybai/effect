// ScopedCache.makeWith: "Each lookup runs in its own entry scope, and that scope is
// closed when the entry is invalidated, is evicted by capacity, or when the
// cache's owning scope closes."
// `ScopedCache.refresh` runs the lookup in a new scope and calls `timeToLive`
// before it stores the entry. When `timeToLive` throws, `refresh` dies as it
// should, but no one closes the new scope, not even the closing cache. `get`
// guards the same call with `try`/`finally` and does not leak, and #7612 already
// closed this gap for a lookup callback that throws.
import * as Effect from "effect/Effect"
import * as ScopedCache from "effect/ScopedCache"

let acquired = 0
let released = 0
let calls = 0

const exit = await Effect.runPromise(Effect.scoped(Effect.gen(function*() {
  const cache = yield* ScopedCache.makeWith({
    capacity: 10,
    lookup: (_: string) => Effect.acquireRelease(Effect.sync(() => ++acquired), () => Effect.sync(() => ++released)),
    timeToLive: () => {
      if (++calls > 1) throw new Error("no time to live")
      return "1 hour"
    }
  })
  yield* ScopedCache.get(cache, "key")
  return yield* Effect.exit(ScopedCache.refresh(cache, "key"))
})))

console.log({ refresh: exit._tag, acquired, released })
if (acquired !== released) {
  console.log("BUG: the resource outlives the cache")
  process.exitCode = 1
}
