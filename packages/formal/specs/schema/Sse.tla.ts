// @heap 10000
// @mutant encoding/Sse.ts :: discardTrailingNewline = chunk.charCodeAt(lineEnd) === CR => discardTrailingNewline = false
// @mutant encoding/Sse.ts :: line = pending.join("") => line = pending[0]
// @mutant encoding/Sse.ts :: isFirstChunk && chunk.startsWith(BOM) => chunk.startsWith(BOM)
import * as Sse from "effect/encoding/Sse"

type Chunk = "data: x\n" | "event:y\r" | "id:" | "retry:1\r\n" | "1" | "\r" | "\n" | "\uFEFF"

let feeds = 0
let text = ""
let emitted: Array<Sse.AnyEvent> = []

const parser = Sse.makeParser((event) => {
  emitted = [...emitted, event]
})

export const feed = (chunk: Chunk) => {
  if (feeds === 4) return
  feeds++
  text += chunk
  parser.feed(chunk)
}

const names: Record<string, string> = { "\n": "LF", "\r": "CR", "\uFEFF": "BOM" }
const toSequence = (value: string) => [...value].map((char) => names[char] ?? char)

/** @refines ./SseSample.tla */
export const refinesSse = () => ({
  feeds,
  text: toSequence(text),
  events: emitted.map((event) => {
    const id = event._tag === "Retry" ? event.lastEventId : event.id
    return {
      tag: event._tag,
      id: id === undefined ? [] : [toSequence(id)],
      event: event._tag === "Retry" ? [] : toSequence(event.event),
      data: event._tag === "Retry" ? ["1"] : toSequence(event.data)
    }
  })
})
