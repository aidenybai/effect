// @heap 10000
// @mutant http/HttpClientRequest.ts :: const needsTrim = endsWithSlash && startsWithSlash => const needsTrim = startsWithSlash
// @mutant http/HttpClientResponse.ts :: } else if (status >= 300 && status < 400 && cases["3xx"]) { => } else if (status > 300 && status < 400 && cases["3xx"]) {
// @mutant http/HttpClientRequest.ts :: Headers.setAll(self.headers, input) => Headers.fromInput(input)
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Base64 from "effect/encoding/Base64"
import * as HttpBody from "effect/http/HttpBody"
import * as HttpClientRequest from "effect/http/HttpClientRequest"
import * as HttpClientResponse from "effect/http/HttpClientResponse"
import * as HttpServerResponse from "effect/http/HttpServerResponse"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

type Base = "http://a.test" | "http://a.test/" | "http://a.test/x" | "http://a.test/x/"
type Path = "" | "y" | "/y" | "y/" | "/y/z/"

/** Paths are joined by exactly one slash, and the order in which the parts are joined doesn't matter. */
export const joinsPaths = (base: Base, a: Path, b: Path) => {
  const { url } = HttpClientRequest.get(base).pipe(HttpClientRequest.appendUrl(a), HttpClientRequest.appendUrl(b))
  check(!url.slice("http://".length).includes("//"), url)
  const segments = (text: string) => text.split("/").filter((part) => part !== "").join("/")
  check(segments(url) === segments(`${base}/${a}/${b}`), url)
  if (a !== "") {
    const other = HttpClientRequest.get(a).pipe(HttpClientRequest.prependUrl(base), HttpClientRequest.appendUrl(b))
    check(other.url === url, `${other.url} and ${url}`)
  }
}

/** The headers of a body follow the body, and the ones that were set by hand for the request stay. */
export const bodyHeaders = (first: "" | "a" | "äa", second: "none" | "" | "ä", isJson: boolean) => {
  const start = HttpClientRequest.post("http://a.test", { headers: { "x-own": "1", "content-language": "de" } })
  const text = isJson ? JSON.stringify(first) : first
  let request = start.pipe(isJson ? HttpClientRequest.bodyJsonUnsafe(first) : HttpClientRequest.bodyText(first))
  const lengthOf = (text: string) => new TextEncoder().encode(text).length
  check(request.headers["content-length"] === String(lengthOf(text)), "the first length")
  if (second !== "none") request = HttpClientRequest.bodyText(request, second)
  check(request.headers["content-length"] === String(lengthOf(second === "none" ? text : second)), "the length")
  check(
    request.headers["content-type"] === (isJson && second === "none" ? "application/json" : "text/plain"),
    "the type"
  )
  check(request.headers["x-own"] === "1", "an own header")
  const empty = HttpClientRequest.setBody(request, HttpBody.empty)
  check(empty.headers["content-length"] === undefined && empty.headers["content-type"] === undefined, "no body")
  check(start.headers["content-length"] === undefined, "changed the request it started from")
}

/** `setHeaders` only replaces the headers that it names, in any case. */
export const setsHeaders = (key: "a" | "A" | "b", other: "a" | "B") => {
  const request = HttpClientRequest.get("http://a.test", { headers: { [key]: "1" } }).pipe(
    HttpClientRequest.setHeaders({ [other]: "2" })
  )
  check(request.headers[other.toLowerCase()] === "2", "the new header")
  if (key.toLowerCase() !== other.toLowerCase()) check(request.headers[key.toLowerCase()] === "1", "the old header")
}

type Text = "" | "a" | "ä" | ":" | " "

/** The credentials come back as RFC 7617 reads them: the user name ends at the first colon. */
export const basicAuth = (user: Exclude<Text, ":">, a: Text, b: Text) => {
  const { headers } = HttpClientRequest.get("http://a.test").pipe(HttpClientRequest.basicAuth(user, a + b))
  const text = Result.getOrThrow(Base64.decodeString(headers.authorization!.slice("Basic ".length)))
  check(text.slice(0, text.indexOf(":")) === user && text.slice(text.indexOf(":") + 1) === a + b, text)
}

type Status = 199 | 200 | 204 | 299 | 300 | 399 | 400 | 404 | 499 | 500 | 599 | 600

/** The case of a status wins over the one of its class, and `orElse` takes the rest. */
export const matchesStatus = (status: Status, hasClasses: boolean) => {
  const cases = {
    204: () => "204",
    404: () => "404",
    ...(hasClasses ? { "2xx": () => "2", "3xx": () => "3", "4xx": () => "4", "5xx": () => "5" } : {}),
    orElse: () => "else"
  }
  const response = { status } as HttpClientResponse.HttpClientResponse
  const expected = status === 204 || status === 404
    ? String(status)
    : hasClasses && status >= 200 && status < 600
    ? String(status)[0]
    : "else"
  check(HttpClientResponse.matchStatus(response, cases) === expected, `${status}`)
}

/** Changing a response keeps the rest of it, and the original. */
export const responseIsImmutable = (status: 201 | 204, isFirst: boolean) => {
  const original = HttpServerResponse.text("text", { headers: { a: "1" } })
  const setStatus = HttpServerResponse.setStatus(status)
  const setHeader = HttpServerResponse.setHeader("b", "2")
  const response = isFirst ? original.pipe(setStatus, setHeader) : original.pipe(setHeader, setStatus)
  check(response.status === status && response.headers.a === "1" && response.headers.b === "2", "the response")
  check(response.body === original.body, "the body")
  check(original.status === 200 && original.headers.b === undefined, "the original")
}
