// `Cache.invalidate` "Invalidates the entry associated with the specified key in the cache", and `Cache.refresh` always
// overwrites the value of its key. When a key is invalidated while a refresh of it runs, the refresh still stores its
// value, so a `get` after the invalidation returns what a lookup from before it read. The docs of both hold, and don't
// say which one wins. `ScopedCache` does the same.
import * as Cache from "effect/Cache"
import * as Deferred from "effect/Deferred"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"

const program = Effect.gen(function*() {
  let source = "old"
  const gate = yield* Deferred.make<void>()
  let isSlow = false
  const cache = yield* Cache.make({
    capacity: 10,
    lookup: (_: "key") => {
      const read = source
      return isSlow ? Effect.as(Deferred.await(gate), read) : Effect.succeed(read)
    }
  })
  yield* Cache.get(cache, "key")
  isSlow = true
  const refresh = yield* Effect.forkChild(Cache.refresh(cache, "key"), { startImmediately: true })
  isSlow = false
  source = "new"
  yield* Cache.invalidate(cache, "key")
  yield* Deferred.succeed(gate, undefined)
  yield* Fiber.join(refresh)
  return yield* Cache.get(cache, "key")
})

const value = await Effect.runPromise(program)
console.log(
  value === "old"
    ? "UNDECIDED: a get after invalidate returns a value that was read before it"
    : "a get after invalidate reads again"
)
process.exitCode = value === "old" ? 1 : 0
