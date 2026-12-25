// @heap 10000
// @mutant http/HttpStaticServer.ts :: end: end < fileSize ? end : fileSize - BigInt(1) => end: end <= fileSize ? end : fileSize - BigInt(1)
// @mutant http/HttpStaticServer.ts :: start: fileSize > suffixLength ? fileSize - suffixLength : BigInt(0) => start: fileSize - suffixLength
// @mutant http/HttpStaticServer.ts :: return Option.getOrUndefined(path.resolveWithin(root, relativePath)) => return path.join(root, relativePath)
// @mutant http/HttpStaticServer.ts :: if (etag === undefined || !etag.startsWith("\"") || !entityTagList.test(ifMatch)) { => if (etag === undefined || !entityTagList.test(ifMatch)) {
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Effect from "effect/Effect"
import * as FileSystem from "effect/FileSystem"
import * as Headers from "effect/http/Headers"
import * as HttpPlatform from "effect/http/HttpPlatform"
import * as HttpServerRequest from "effect/http/HttpServerRequest"
import * as HttpServerResponse from "effect/http/HttpServerResponse"
import * as HttpStaticServer from "effect/http/HttpStaticServer"
import * as Layer from "effect/Layer"
import * as Path from "effect/Path"
import { check, World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const root = "/srv/www"

/** What the server read from the file system for one request. */
let size = 0
let etag = "\"tag\""
let stats: Array<string> = []
let reads: Array<{ readonly path: string; readonly status: number; readonly offset: number; readonly count: number }> =
  []

const services = Layer.mergeAll(
  Path.layer,
  FileSystem.layerNoop({
    stat: (path) =>
      Effect.sync(() => {
        stats.push(path)
        return { type: "File", size: BigInt(size) } as unknown as FileSystem.File.Info
      })
  }),
  Layer.succeed(
    HttpPlatform.HttpPlatform,
    {
      fileResponse: (path: string, options?: { status?: number; offset?: bigint; bytesToRead?: bigint }) =>
        Effect.sync(() => {
          const status = options?.status ?? 200
          reads.push({
            path,
            status,
            offset: Number(options?.offset ?? 0),
            count: Number(options?.bytesToRead ?? size)
          })
          return HttpServerResponse.empty({ status, headers: { etag } })
        })
    } as unknown as HttpPlatform.HttpPlatform["Service"]
  )
)

const world = new World()
const app = world.sync(Effect.provide(HttpStaticServer.make({ root }), services))

const get = (url: string, headers: Record<string, string>) => {
  stats = []
  reads = []
  const request = { method: "GET", url, originalUrl: url, headers: Headers.fromInput(headers) }
  return world.syncExit(
    Effect.provideService(
      app,
      HttpServerRequest.HttpServerRequest,
      request as unknown as HttpServerRequest.HttpServerRequest
    )
  )
}

type Position = "" | "0" | "1" | "2" | "3" | "9"

/** The bytes of the file that a range asks for by RFC 9110, or undefined where it isn't a range. */
const requested = (first: Position, last: Position, length: number) => {
  if (first === "" && last === "") return undefined
  const positions = Array.from({ length }, (_, index) => index)
  if (first === "") return positions.filter((index) => index >= length - Number(last))
  return positions.filter((index) => index >= Number(first) && (last === "" || index <= Number(last)))
}

/** A range gets the bytes it asks for, 416 where there are none, and the whole file when it can't be read. */
export const servesRanges = (first: Position, last: Position, length: 0 | 1 | 2 | 3) => {
  size = length
  etag = "\"tag\""
  const exit = get("/file.txt", { range: `bytes=${first}-${last}` })
  check(exit._tag === "Success", "the request failed")
  if (exit._tag !== "Success") return
  const { headers, status } = exit.value
  const expected = requested(first, last, length)
  if (expected === undefined) {
    check(status === 200, `status ${status} for no range`)
  } else if (expected.length === 0) {
    check(status === 416 && headers["content-range"] === `bytes */${length}`, `status ${status} for no bytes`)
    check(reads.length === 0, "read a file for no bytes")
  } else {
    const [read] = reads
    check(status === 206 && read.status === 206, `status ${status} for a range`)
    check(read.offset === expected[0] && read.count === expected.length, `read ${read.count} from ${read.offset}`)
    const end = expected[0] + expected.length - 1
    check(headers["content-range"] === `bytes ${expected[0]}-${end}/${length}`, headers["content-range"]!)
  }
}

type Segment = "a" | ".." | "%2e%2E" | "." | "" | "..%2f.." | "%2Fetc" | "a%00" | "%"

/** No path of a request leaves the root. */
export const staysInRoot = (a: Segment, b: Segment) => {
  size = 1
  const exit = get(`/${a}/${b}?/../..`, {})
  for (const path of [...stats, ...reads.map((read) => read.path)]) {
    check(path === root || path.startsWith(`${root}/`), `read ${path}`)
    check(!path.split("/").includes("..") && !path.includes("\0"), `read ${path}`)
  }
  check((exit._tag === "Success") === (reads.length > 0), "a file without a response")
}

type Given = "" | "*" | "\"tag\"" | "\"other\""
type Tags = "*" | "\"tag\"" | "W/\"tag\"" | "\"other\"" | "\"other\", \"tag\"" | "\"tag" | "\"a,b\",W/\"tag\""

/** `If-Match` compares strongly, `If-None-Match` weakly, and `If-Match` comes first (RFC 9110, 13.2.2). */
export const comparesTags = (isWeak: boolean, tags: Tags | "", other: Given, isFirst: boolean) => {
  const [ifMatch, ifNoneMatch] = isFirst ? [tags, other] : [other, tags]
  size = 1
  etag = isWeak ? "W/\"tag\"" : "\"tag\""
  const exit = get("/file.txt", {
    ...(ifMatch === "" ? {} : { "if-match": ifMatch }),
    ...(ifNoneMatch === "" ? {} : { "if-none-match": ifNoneMatch })
  })
  check(exit._tag === "Success", "the request failed")
  if (exit._tag !== "Success") return
  const strong = ["*", "\"tag\"", "\"other\", \"tag\""]
  const isRefused = ifMatch !== "" && ifMatch !== "*" && (isWeak || !strong.includes(ifMatch))
  const isKnown = [...strong, "W/\"tag\"", "\"a,b\",W/\"tag\""].includes(ifNoneMatch)
  const expected = isRefused ? 412 : isKnown ? 304 : 200
  check(exit.value.status === expected, `status ${exit.value.status} instead of ${expected}`)
  if (expected === 304) check(exit.value.headers["etag"] === etag, "304 without the tag")
}
