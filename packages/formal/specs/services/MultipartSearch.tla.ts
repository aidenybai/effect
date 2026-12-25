// @mutant http/MultipartParser/internal/search.ts :: state.previousChunkLength = earliestIndex + 1 => state.previousChunkLength = earliestIndex
// @mutant http/MultipartParser/internal/search.ts :: pos = match + state.needleLength => pos = match + 1
// @mutant http/MultipartParser/internal/search.ts :: chunk[chunkLength - 1 - index] === state.firstByte && => false &&
import * as Search from "effect/http/MultipartParser/Search"
import { check } from "../../src/World.ts"

/**
 * The first byte is nowhere else in the needle, as in the boundary of a multipart body. Otherwise a split
 * can lose a match: see repros/bugs/services-multipart-search-split.ts.
 */
type Needle = "a" | "ab" | "abb" | "abcb"
type Letter = "a" | "b" | "c"

const toBytes = (text: string) => Uint8Array.from(text, (letter) => letter.charCodeAt(0))

const find = (needle: string, writes: ReadonlyArray<string>) => {
  const pieces: Array<string> = []
  const search = Search.make(needle, (index, bytes) => {
    while (pieces.length <= index) pieces.push("")
    pieces[index] += String.fromCharCode(...bytes)
  })
  for (const text of writes) search.write(toBytes(text))
  search.end()
  return pieces
}

/** The pieces are those of `String.split`, however the bytes are split between writes. */
export const splitsLikeAString = (
  needle: Needle,
  a: Letter,
  b: Letter,
  c: Letter,
  d: Letter,
  first: 0 | 1 | 2 | 3,
  second: 2 | 3 | 4
) => {
  const text = a + b + c + d
  const pieces = find(needle, [text.slice(0, first), text.slice(first, second), text.slice(Math.max(first, second))])
  // The search reports no empty piece at the end.
  const expected = text.split(needle)
  while (expected.length > 0 && expected[expected.length - 1] === "") expected.pop()
  check(pieces.join("|") === expected.join("|"), `${text} at ${first} and ${second}: ${pieces.join("|")}`)
}
