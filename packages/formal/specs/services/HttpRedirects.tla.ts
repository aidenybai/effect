// @heap 10000
// @mutant http/HttpClient.ts :: redirects >= (maxRedirects ?? 10) => redirects > (maxRedirects ?? 10)
// @mutant http/HttpClient.ts :: const crossOriginHeaders = ["authorization", => const crossOriginHeaders = ["authorisation",
// @mutant http/HttpClient.ts :: (response.status === 303 && request.method !== "GET" && request.method !== "HEAD") => (response.status === 303 && request.method !== "GET")
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Effect from "effect/Effect"
import * as Headers from "effect/http/Headers"
import * as HttpClient from "effect/http/HttpClient"
import * as HttpClientRequest from "effect/http/HttpClientRequest"
import type { HttpClientResponse } from "effect/http/HttpClientResponse"
import * as References from "effect/References"
import { check, World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const world = new World()

interface Seen {
  readonly request: HttpClientRequest.HttpClientRequest
  readonly signal: AbortSignal
}

/** Follows redirects from one answer to the next, and gives every request that was sent and the last answer. */
const follow = (
  request: HttpClientRequest.HttpClientRequest,
  answers: (index: number) => { readonly status: number; readonly location?: string },
  max?: number
) => {
  const seen: Array<Seen> = []
  const client = HttpClient.make((request, _url, signal) =>
    Effect.sync(() => {
      const { location, status } = answers(seen.length)
      seen.push({ request, signal })
      const headers = Headers.fromInput(location === undefined ? {} : { location })
      return { request, status, headers } as unknown as HttpClientResponse
    })
  ).pipe(HttpClient.followRedirects(max))
  const response = world.sync(Effect.provideService(client.execute(request), References.TracerEnabled, false))
  return { seen, response }
}

/** At most `max` redirects are followed, every answer on the way is released, and the last one is kept. */
export const boundsRedirects = (max: 0 | 1 | 2 | 3, length: 0 | 1 | 2 | 3) => {
  const { response, seen } = follow(
    HttpClientRequest.get("http://a.test/0"),
    (index) => index < length ? { status: 302, location: `/${index + 1}` } : { status: 200 },
    max
  )
  check(seen.length === Math.min(max, length) + 1, `${seen.length} requests`)
  check(response.status === (length > max ? 302 : 200), `status ${response.status}`)
  for (const [index, { request, signal }] of seen.entries()) {
    check(request.url === `http://a.test/${index}`, request.url)
    check(signal.aborted === (index < seen.length - 1), `answer ${index} is ${signal.aborted ? "" : "not "}aborted`)
  }
}

type Status = 301 | 302 | 303 | 307 | 308
type Method = "GET" | "HEAD" | "POST" | "PUT"

/** The method after a redirect by the fetch standard (HTTP-redirect fetch, step 12). */
export const keepsMethod = (status: Status, method: Method) => {
  const request = HttpClientRequest.make(method)("http://a.test/").pipe(
    method === "POST" || method === "PUT" ? HttpClientRequest.bodyText("text") : (self) => self
  )
  const { seen } = follow(request, (index) => index === 0 ? { status, location: "/next" } : { status: 200 })
  const isGet = ((status === 301 || status === 302) && method === "POST") ||
    (status === 303 && method !== "GET" && method !== "HEAD")
  const next = seen[1].request
  check(next.method === (isGet ? "GET" : method), `${method} became ${next.method}`)
  check(next.body._tag === (isGet ? "Empty" : request.body._tag), `the body ${next.body._tag}`)
  if (isGet) {
    check(next.headers["content-type"] === undefined && next.headers["content-length"] === undefined, "headers")
  }
}

type Target = "/x" | "http://a.test/x" | "https://a.test/x" | "http://b.test/x" | "http://a.test:81/x"

/** Secrets only follow a redirect to the same origin, and they never come back later. */
export const keepsSecrets = (first: Target, second: Target) => {
  const request = HttpClientRequest.get("http://a.test/", {
    headers: { authorization: "secret", cookie: "secret", "x-other": "kept" }
  })
  const { seen } = follow(
    request,
    (index) => index < 2 ? { status: 307, location: [first, second][index] } : { status: 200 }
  )
  let hasSecret = true
  let origin = "http://a.test"
  for (const { request } of seen) {
    const next = new URL(request.url).origin
    hasSecret &&= next === origin
    origin = next
    check((request.headers.authorization === "secret") === hasSecret, `authorization for ${request.url}`)
    check((request.headers.cookie === "secret") === hasSecret, `cookie for ${request.url}`)
    check(request.headers["x-other"] === "kept", "another header")
  }
}
