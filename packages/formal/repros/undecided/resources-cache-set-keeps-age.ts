// A full Cache evicts the key that was used least recently: `get` makes a key recent (test "LRU eviction - access order
// determines eviction"). `Cache.set` on a key that is already in the cache replaces the value but keeps the old place of
// the key, so the next new key evicts the value that was just set. The docs of `set` say "Adding another entry evicts
// oldest", and not whether the oldest key or the oldest value is meant. `ScopedCache.set` does the same.
import * as Cache from "effect/Cache"
import * as Effect from "effect/Effect"

const program = Effect.gen(function*() {
  const cache = yield* Cache.make({ capacity: 2, lookup: (key: string) => Effect.succeed(`looked up ${key}`) })
  yield* Cache.set(cache, "a", "old")
  yield* Cache.set(cache, "b", "older than the new value of a")
  yield* Cache.set(cache, "a", "new")
  yield* Cache.set(cache, "c", "one key too many")
  return { a: yield* Cache.has(cache, "a"), b: yield* Cache.has(cache, "b") }
})

const result = await Effect.runPromise(program)
console.log(result)
if (!result.a && result.b) {
  console.log("UNDECIDED: the value that was just set is evicted before an older one")
  process.exitCode = 1
}
