// @heap 10000
// @mutant encoding/Ndjson.ts :: afterCR = byte === CR => afterCR = false
// @mutant encoding/Ndjson.ts :: line.set(bytes, offset) => line.set(bytes, 0)
// @mutant Channel.ts :: decoder.decode(bytes, streamOptions) => decoder.decode(bytes)
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that decode.
import "./utf8.ts"
import * as Channel from "effect/Channel"
import * as Ndjson from "effect/encoding/Ndjson"
import { check } from "../../src/World.ts"
import { isSplitInvariant, run } from "./stream.ts"

type Bytes = "1" | "\"é\"" | "\"😀\"" | "\n" | "\r" | "BOM" | "cut"

const bytes: Record<Bytes, ReadonlyArray<number>> = {
  "1": [0x31],
  "\"é\"": [0x22, 0xc3, 0xa9, 0x22],
  "\"😀\"": [0x22, 0xf0, 0x9f, 0x98, 0x80, 0x22],
  "\n": [0x0a],
  "\r": [0x0d],
  BOM: [0xef, 0xbb, 0xbf],
  cut: [0xe2, 0x82]
}
const concat = (...pieces: ReadonlyArray<Bytes>) => new Uint8Array(pieces.flatMap((piece) => bytes[piece]))

export const ndjsonIsSplitInvariant = (a: Bytes, b: Bytes, c: Bytes) => {
  check(isSplitInvariant(() => Ndjson.decode(), concat(a, b, c)), "a split changes the values")
}

export const ndjsonLimitIsSplitInvariant = (a: Bytes, b: Bytes, maxLineBytes: 1 | 4 | 5) => {
  check(isSplitInvariant(() => Ndjson.decode({ maxLineBytes }), concat(a, b)), "a split changes the values")
}

export const textIsSplitInvariant = (a: Bytes, b: Bytes, c: Bytes) => {
  const show = (outcome: { readonly items: ReadonlyArray<unknown> }) => outcome.items.join("")
  check(isSplitInvariant(() => Channel.decodeText(), concat(a, b, c), show), "a split changes the text")
}

/** The two decoders of Ndjson agree on valid UTF-8. */
export const bytesAgreeWithText = (a: Bytes, b: Bytes, c: Bytes) => {
  if (a === "cut" || b === "cut" || c === "cut") return
  // Only the byte decoder strips a leading byte order mark.
  if (a === "BOM") return
  const input = concat(a, b, c)
  const fromBytes = run(Ndjson.decode(), [input])
  const fromText = run(Ndjson.decodeString(), [new TextDecoder().decode(input)])
  check(JSON.stringify(fromBytes) === JSON.stringify(fromText), "the values differ")
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
