// @heap 10000
// @mutant encoding/Sse.ts :: if (isFirstChunk && chunk.startsWith(BOM)) { => if (false) {
// @mutant encoding/Sse.ts :: data: ${event.data.replace(/\r\n|\r|\n/g, "\ndata: ")} => data: ${event.data}
// @mutant encoding/Sse.ts :: failure = event => failure = undefined
import * as Sse from "effect/encoding/Sse"
import { check } from "../../src/World.ts"
import { isSplitInvariant, run } from "./stream.ts"

type Piece = "data: a\n" | "\r" | "\n" | "id: 1\r\n" | "event" | ": b" | "\uFEFF"

// Without a `retry` line, because of repros/bugs/schema-sse-retry.ts.
export const decodeIsSplitInvariant = (a: Piece, b: Piece, c: Piece) => {
  check(isSplitInvariant(() => Sse.decode(), a + b + c), "a split changes the events")
}

export const skipsOneByteOrderMark = (a: Piece, b: Piece) => {
  const text = JSON.stringify(run(Sse.decode(), [a + b]))
  const marked = JSON.stringify(run(Sse.decode(), ["\uFEFF" + a + b]))
  check(a === "\uFEFF" || text === marked, "a byte order mark changes the events")
}

type Data = "" | "a" | " a" | "a\nb" | "\n" | "id: 1" | ":"
type Name = "message" | "x" | " x"
type Id = undefined | "" | "1" | " 1"

export const decodesWhatItEncodes = (data: Data, event: Name, id: Id, next: Data) => {
  const events = [data, next].map((data) => ({ _tag: "Event" as const, id, event, data }))
  const text = run(Sse.encode(), events).items
  const decoded = run(Sse.decode(), text)
  check(decoded.error === undefined, "the text doesn't decode")
  check(JSON.stringify(decoded.items) === JSON.stringify(events), "the events change")
}

export const retryStopsTheStream = (millis: 0 | 1 | 10 | 86400000, id: Id, tail: "" | "\n") => {
  const prefix = id === undefined ? "" : `id: ${id}\n`
  const outcome = run(Sse.decode(), [`${prefix}retry: ${millis}\n${tail}`, "data: a\n\n"])
  check(outcome.items.length === 0, "an event follows the retry")
  check(outcome.error !== undefined && outcome.error.includes("\"Retry\""), "the retry is lost")
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
