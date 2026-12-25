// @mutant http/MultipartParser/internal/headers.ts :: state.previousChunk = chunk.subarray(start) => state.previousChunk = undefined
// @mutant http/MultipartParser/internal/headers.ts :: state.pairs === constMaxPairs => state.pairs > constMaxPairs
// @mutant http/MultipartParser/internal/headers.ts :: state.key.length === 0 => state.key.length < 0
// @mutant http/MultipartParser/internal/headers.ts :: } else if (state.crlf === 3) { => } else if (state.crlf === 5) {
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as HeadersParser from "effect/http/MultipartParser/HeadersParser"
import { check } from "../../src/World.ts"

const toBytes = (text: string) => Uint8Array.from(text, (char) => char.charCodeAt(0))

/** The only character above ASCII in this file. */
const fromUtf8 = (text: string) => text.replace("\u00c3\u00a9", "\u00e9")

type Fields = ReadonlyArray<readonly [string, string]>

const parse = (chunks: ReadonlyArray<string>) => {
  const parser = HeadersParser.make()
  let length = 0
  for (const chunk of chunks) {
    const result = parser(toBytes(chunk), 0)
    if (result._tag === "Failure") return result.reason
    if (result._tag === "Headers") {
      const { headers } = result
      const fields: Fields = Object.keys(headers).flatMap((name) =>
        [headers[name]].flat().map((value) => [name, value] as const)
      )
      return { fields, end: length + result.endPosition }
    }
    length += chunk.length
  }
  return "Continue"
}

/** What RFC 7230 says about the lines, for values without a carriage return. */
const read = (text: string) => {
  const fields: Array<readonly [string, string]> = []
  let rest = text
  while (true) {
    const name = /^[!#$%&'*+\-.^_`|~0-9A-Za-z]*/.exec(rest)![0]
    if (name === rest) return "Continue"
    if (name === "" || rest[name.length] !== ":") return "InvalidHeaderName"
    const value = /^[\t\x20-\x7e\x80-\xff]*/.exec(rest.slice(name.length + 1))![0]
    rest = rest.slice(name.length + 1 + value.length)
    if (rest === "") return "Continue"
    if (!rest.startsWith("\r\n")) return "InvalidHeaderValue"
    fields.push([name.toLowerCase(), fromUtf8(value.replace(/^[ \t]+/, ""))])
    if (rest.startsWith("\r\n\r\n")) return { fields, end: text.length - rest.length + 4 }
    rest = rest.slice(2)
  }
}

const show = (result: ReturnType<typeof parse>) =>
  typeof result === "string" ? result : JSON.stringify([
    [...result.fields].sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0),
    result.end
  ])

type Name = "a" | "B-1" | "" | "a b" | "a("
type Value = "" | "x" | "x y" | "x:\t" | "\u00c3\u00a9" | "x\u0001" | "x\ny" | "x\u007f"

/**
 * A block means what the RFC says, for values without a carriage return.
 */
export const readsLines = (
  first: Name,
  value: Value,
  second: "a" | "A" | "b" | "c:d",
  space: "" | " " | "\t ",
  isWhole: boolean
) => {
  const text = `${first}:${space}${value}\r\n${second}:z${isWhole ? "\r\n\r\nbody" : ""}`
  check(show(parse([text])) === show(read(text)), `${JSON.stringify(text)}: ${show(parse([text]))}`)
}

const blocks = {
  two: "a:x y\r\nB-1:\r\na:\u00c3\u00a9:\r\n\r\nbody",
  name: "a:x\r\n b:y\r\n\r\n",
  value: "a:x\r\nb:y\u0000z\r\n\r\n",
  line: "a:x\r\nb:y\nc:z\r\n\r\n",
  returns: "a:x\r\n\rb:y\r\n\r\n"
} as const

type Cut = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22

/**
 * The chunks don't matter. Spaces after the colon, which stay when a chunk ends before them, are
 * repros/undecided/services-multipart-header-space.ts. An empty chunk between the bytes of a line break loses the
 * lines after it: repros/bugs/services-multipart-empty-chunk.ts.
 */
export const anySplit = (kind: keyof typeof blocks, first: Cut, second: Cut) => {
  const text = blocks[kind]
  if (first > second || second > text.length) return
  if (first === second && /\r$|[^\n]\r\n$/.test(text.slice(0, first))) return
  const chunks = [text.slice(0, first), text.slice(first, second), text.slice(second)]
  check((typeof parse([text]) === "string") === (typeof read(text) === "string"), `${kind}: ${show(parse([text]))}`)
  check(show(parse(chunks)) === show(parse([text])), `${kind} at ${first} and ${second}: ${show(parse(chunks))}`)
}

/** At most 101 headers: the limit is only seen at the end of the one after the hundredth. */
export const limitsPairs = (count: 1 | 100 | 101 | 102) => {
  const result = parse([`${"a:b\r\n".repeat(count)}\r\n`])
  check(
    count <= 101 ? typeof result !== "string" && result.fields.length === count : result === "TooManyHeaders",
    `${count} headers: ${typeof result === "string" ? result : result.fields.length}`
  )
}

/** A parser starts again after a block and after an error. */
export const startsAgain = (kind: keyof typeof blocks) => {
  const parser = HeadersParser.make()
  parser(toBytes(blocks[kind]), 0)
  const result = parser(toBytes("c:d\r\n\r\n"), 0)
  check(result._tag === "Headers" && JSON.stringify(result.headers) === `{"c":"d"}`, `after ${kind}: ${result._tag}`)
}

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0
