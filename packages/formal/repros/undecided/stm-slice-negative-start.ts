// `TxChunk.slice` keeps "only the elements in the specified range", "from `start` to `end` (exclusive)".
// Here: a negative start moves the end, so `slice(-1, 1)` keeps the elements 0 and 1. The range -1 to 1 holds only element
// 0, and `Array.prototype.slice`, which counts from the end, keeps nothing. No doc says what a negative start means.
import * as Chunk from "effect/Chunk"
import * as Effect from "effect/Effect"
import * as TxChunk from "effect/TxChunk"

const kept = await Effect.runPromise(Effect.gen(function*() {
  const chunk = yield* TxChunk.fromIterable(["0", "1", "2"])
  yield* TxChunk.slice(chunk, -1, 1)
  return Chunk.toReadonlyArray(yield* TxChunk.get(chunk))
}))
console.log("slice(-1, 1) of 0, 1, 2 keeps", kept)
process.exitCode = kept.length > 1 ? 1 : 0
