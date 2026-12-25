// @mutant http/MultipartParser/internal/headers.ts :: state.previousChunk = chunk.subarray(start) => state.previousChunk = undefined
// @mutant http/MultipartParser/internal/multipart.ts :: state.headerSkip = 2 // skip the first \r\n => state.headerSkip = 0
// @mutant http/MultipartParser/internal/multipart.ts :: constCR, => undefined,
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as MultipartParser from "effect/http/MultipartParser"
import { check } from "../../src/World.ts"

const disposition = "Content-Disposition: form-data; name="
const bodies = {
  field: `--b\r\n${disposition}"a"\r\n\r\nh\r\n-\r\n--b--\r\n`,
  file: `.\r\n--b\r\n${disposition}a; filename="x"\r\nX:y\r\nX:z\r\n\r\n\r\r\n--b--`,
  broken: `--b\r\nbad header\r\n\r\nx\r\n--b\r\n${disposition}c\r\n\r\n\r\n--b--`,
  ended: `--b\r\n${disposition}a\r\n\r\nx\r\n--b`
} as const

const toBytes = (text: string) => Uint8Array.from(text, (char) => char.charCodeAt(0))
const toText = (bytes: Uint8Array) => Array.from(bytes, (byte) => String.fromCharCode(byte)).join("")

// The spaces after a colon stay if a chunk ends there: repros/undecided/services-multipart-header-space.ts
const show = (headers: MultipartParser.PartInfo["headers"]) =>
  Object.keys(headers).map((key) => [key, [headers[key]].flat().map((value) => value.trimStart())])

const parse = (text: string, cuts: ReadonlyArray<number>) => {
  const events: Array<string> = []
  const parser = MultipartParser.make({
    headers: { "content-type": "multipart/form-data; boundary=b" },
    onField: (info, value) => {
      events.push(JSON.stringify(["field", info.name, show(info.headers), toText(value)]))
    },
    onFile: (info) => {
      let content = ""
      return (chunk) => {
        if (chunk === null) events.push(JSON.stringify(["file", info.name, info.filename, show(info.headers), content]))
        else content += toText(chunk)
      }
    },
    onError: (error) => {
      events.push(error._tag)
    },
    onDone: () => {
      events.push("done")
    }
  })
  const bytes = toBytes(text)
  let start = 0
  for (const cut of [...cuts, bytes.length]) {
    parser.write(bytes.slice(start, cut))
    start = Math.max(start, cut)
  }
  parser.end()
  return events
}

type Digit = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9

/** Up to three chunks that end anywhere have the same parts as the whole body. */
export const anySplit = (
  kind: "field" | "file" | "broken" | "ended",
  tens: Digit,
  ones: Digit,
  second: 0 | 1 | 2 | 7
) => {
  const text = bodies[kind]
  const cut = tens * 10 + ones
  if (cut + second > text.length) return
  const whole = parse(text, [])
  const split = parse(text, [cut, cut + second])
  check(split.join() === whole.join(), `${kind} at ${cut} and ${cut + second}: ${split.join()}`)
}

export const contents = (kind: "field" | "file" | "broken" | "ended") => {
  const events = parse(bodies[kind], [])
  check(events.length === { field: 2, file: 2, broken: 3, ended: 1 }[kind], events.join())
  const value = { field: "h\\r\\n-", file: "\\r", broken: "\"\"", ended: "EndNotReached" }[kind]
  check(events.join().includes(value), events.join())
}

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0
