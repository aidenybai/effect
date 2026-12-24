// @heap 10000
// @mutant encoding/Csv.ts :: this.skipLF = c === CR => this.skipLF = false
// @mutant encoding/Csv.ts :: this.size += length - start => this.size = length - start
// @mutant encoding/Csv.ts :: field === "" ? text.slice(i, j) : field + text.slice(i, j) => text.slice(i, j)
import * as Csv from "effect/encoding/Csv"
import { check } from "../../src/World.ts"
import { isSplitInvariant, run } from "./stream.ts"

type Piece = "ab" | "," | "\"" | "\r" | "\n" | "\uFEFF"

export const decodeIsSplitInvariant = (a: Piece, b: Piece, c: Piece, d: Piece) => {
  check(isSplitInvariant(() => Csv.decodeString(), a + b + c + d), "a split changes the records")
}

export const limitIsSplitInvariant = (a: Piece, b: Piece, c: Piece, maxRecordSize: 1 | 3) => {
  check(isSplitInvariant(() => Csv.decodeString({ maxRecordSize }), a + b + c), "a split changes the error")
}

export const headersAreSplitInvariant = (a: Piece, b: Piece, c: Piece) => {
  const decoder = () => Csv.decodeString({ headers: true })
  check(isSplitInvariant(decoder, "x,y\n" + a + b + c), "a split changes the records")
}

type Cell = "" | "a" | "," | "\"" | "\r\n" | "\uFEFF" | " "

export const decodesWhatItEncodes = (a: Cell, b: Cell, c: Cell, d: Cell) => {
  const rows = [[a, b], [c, d]]
  const decoded = run(Csv.decodeString(), run(Csv.encodeString(), rows).items)
  check(decoded.error === undefined && JSON.stringify(decoded.items) === JSON.stringify(rows), "the cells change")
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
