// @heap 10000
// @mutant encoding/JsonArray.ts :: this.escape = escape => this.escape = false
// @mutant encoding/JsonArray.ts :: this.base += text.length => this.base = text.length
// @mutant encoding/JsonArray.ts :: throw this.fail("Syntax", "Unexpected end of input", this.base) => return
import * as JsonArray from "effect/encoding/JsonArray"
import { check } from "../../src/World.ts"
import { isSplitInvariant, type Outcome, run } from "./stream.ts"

type Piece = "[" | "]" | "{\"a\":" | "}" | "," | "1" | "\"\\\"]\"" | " "

// The docs say that a failing chunk drops its elements, so an error compares without them.
const show = (outcome: Outcome) => outcome.error ?? JSON.stringify(outcome.items)

export const decodeIsSplitInvariant = (a: Piece, b: Piece, c: Piece) => {
  check(isSplitInvariant(() => JsonArray.decodeString(), "[" + a + b + c, show), "a split changes the elements")
}

type Tail = "]}" | ",2]}" | "],\"a\":[3]}" | "" | "]"

export const pointerIsSplitInvariant = (
  key: "a" | "b" | "\\u0061",
  first: Piece,
  tail: Tail,
  maxElementSize: 1 | 5
) => {
  const text = `{"b":[0],"${key}":[${first}${tail}`
  const decoder = () => JsonArray.decodeString({ pointer: "/a", maxElementSize })
  check(isSplitInvariant(decoder, text, show), "a split changes the elements")
}

const values = [null, true, 0, -1.5, "", "\"", "\\", "é😀", [], [1, [null]], {}, { a: { b: "]" } }]
type Index = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11

export const decodesWhatItEncodes = (length: 0 | 1 | 2, first: Index, second: Index) => {
  const input = [values[first], values[second]].slice(0, length)
  const text = run(JsonArray.encodeString(), input).items as Array<string>
  const expected = JSON.stringify(input)
  check(JSON.stringify(JSON.parse(text.join(""))) === expected, "the text isn't the JSON array")
  check(show(run(JsonArray.decodeString(), text)) === expected, "the elements change")
}

/** Agrees with `JSON.parse` on what is an array. */
export const acceptsWhatJsonParseDoes = (a: Piece, b: Piece, c: Piece) => {
  const text = a + b + c
  let expected: string | undefined
  try {
    const value = JSON.parse(text)
    if (Array.isArray(value)) expected = JSON.stringify(value)
  } catch {}
  const outcome = run(JsonArray.decodeString(), [text])
  check((outcome.error === undefined ? show(outcome) : undefined) === expected, "JSON.parse disagrees")
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
