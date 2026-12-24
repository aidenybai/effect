// @heap 10000
// @mutant Channel.ts :: chunkBuilder.push(stringBuilder + segment) => chunkBuilder.push(segment)
// @mutant Channel.ts :: midCRLF = true => midCRLF = false
import * as Ndjson from "effect/encoding/Ndjson"
import { check } from "../../src/World.ts"
import { isSplitInvariant, run } from "./stream.ts"

type Piece = "1" | "\"é\"" | "{\"a\":" | "}" | "\n" | "\r" | " "

export const decodeIsSplitInvariant = (a: Piece, b: Piece, c: Piece, ignoreEmptyLines: boolean) => {
  check(isSplitInvariant(() => Ndjson.decodeString({ ignoreEmptyLines }), a + b + c), "a split changes the values")
}

const values = [null, true, 0, -1.5, "", "\n", "\r\n", "é😀\u2028", [], [1, [null]], {}, { a: { b: "\"" } }]
type Index = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11

export const decodesWhatItEncodes = (first: Index, second: Index) => {
  const input = [values[first], values[second]]
  const text = run(Ndjson.encodeString(), input).items as Array<string>
  check(text.join("").split("\n").length === 3, "a value takes more than one line")
  const decoded = run(Ndjson.decodeString(), text)
  check(decoded.error === undefined && JSON.stringify(decoded.items) === JSON.stringify(input), "the values change")
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
