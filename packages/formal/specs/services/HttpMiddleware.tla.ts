// @heap 10000
// @mutant http/HttpMiddleware.ts :: if (peer === undefined || !isTrusted(peer)) return request => if (peer === undefined) return request
// @mutant http/HttpMiddleware.ts :: if (originHeader === undefined || !isAllowedOrigin(originHeader)) return { vary: "Origin" } => if (originHeader === undefined) return { vary: "Origin" }
// @mutant http/internal/compression.ts :: if (quality !== undefined && quality > 0) { => if (quality !== undefined) {
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Effect from "effect/Effect"
import * as Headers from "effect/http/Headers"
import * as HttpEffect from "effect/http/HttpEffect"
import * as HttpMiddleware from "effect/http/HttpMiddleware"
import * as HttpPlatform from "effect/http/HttpPlatform"
import { HttpServerRequest } from "effect/http/HttpServerRequest"
import * as HttpServerResponse from "effect/http/HttpServerResponse"
import * as NetAddress from "effect/net/NetAddress"
import * as Option from "effect/Option"
import * as References from "effect/References"
import { check, World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const world = new World()

const makeRequest = (options: {
  readonly method?: string
  readonly headers: Record<string, string>
  readonly peer?: string
}): HttpServerRequest => {
  const make = (fields: Record<string, unknown>): HttpServerRequest =>
    ({ ...fields, modify: (changes: Record<string, unknown>) => make({ ...fields, ...changes }) }) as never
  return make({
    method: options.method ?? "GET",
    url: "/",
    originalUrl: "/",
    protocol: undefined,
    headers: Headers.fromInput(options.headers),
    remoteAddress: Option.fromUndefinedOr(options.peer),
    peerAddress: Option.fromUndefinedOr(options.peer)
  })
}

const send = (
  request: HttpServerRequest,
  app: Effect.Effect<HttpServerResponse.HttpServerResponse, never, HttpServerRequest>,
  middleware: HttpMiddleware.HttpMiddleware
) => {
  const sent: Array<HttpServerResponse.HttpServerResponse> = []
  world.sync(
    HttpEffect.toHandled(app, (_, response) => Effect.sync(() => void sent.push(response)), middleware).pipe(
      Effect.provideService(HttpServerRequest, request),
      Effect.provideService(References.TracerEnabled, false)
    )
  )
  check(sent.length === 1, `${sent.length} answers`)
  return sent[0]
}

type Address = "1.1.1.1" | "10.0.0.1" | "10.0.0.2" | "[::ffff:10.0.0.2]:80" | "?"
const isTrusted = (address: NetAddress.IpAddress) => NetAddress.formatIp(address).startsWith("10.")

/** What a chain of proxies says about a client: the last address that no trusted proxy has. */
const clientOf = (peer: string, hops: ReadonlyArray<string>) => {
  if (!peer.startsWith("10.")) return peer
  for (let index = hops.length - 1; index >= 0; index--) {
    const hop = hops[index] === "[::ffff:10.0.0.2]:80" ? "10.0.0.2" : hops[index]
    if (hop === "?") return peer
    if (!hop.startsWith("10.") || index === 0) return hop
  }
  return peer
}

/** A client can't choose its own address: nothing that it sends itself counts, only what trusted proxies add. */
export const forwardedAddress = (peer: "1.1.1.1" | "10.0.0.1", a: Address, b: Address, isBoth: boolean) => {
  const hops = isBoth ? [a, b] : [a]
  const request = makeRequest({
    peer,
    headers: {
      host: "own.test",
      "x-forwarded-for": hops.join(", "),
      "x-forwarded-host": hops.map((_, index) => `host${index}.test`).join(","),
      "x-forwarded-proto": hops.map((_, index) => index === 0 ? "https" : "http").join(",")
    }
  })
  let seen = request
  send(
    request,
    Effect.map(HttpServerRequest, (request) => {
      seen = request
      return HttpServerResponse.empty()
    }),
    HttpMiddleware.xForwardedHeaders({ trustedProxies: isTrusted }) as HttpMiddleware.HttpMiddleware
  )
  const expected = clientOf(peer, hops)
  check(Option.getOrUndefined(seen.remoteAddress) === expected, `the client is ${expected}`)
  check(Option.getOrUndefined(seen.peerAddress) === peer, "the peer changed")
  if (peer === "1.1.1.1") check(seen.headers.host === "own.test", "a client that isn't trusted set the host")
  // The host comes from the same entry as the address
  if (seen.headers.host !== "own.test") {
    const index = Number(seen.headers.host!.slice(4, 5))
    check(
      hops[index].includes(expected) && seen.protocol === (index === 0 ? "https" : "http"),
      "the host of another hop"
    )
  }
}

type Origin = "http://a.test" | "http://b.test" | "http://evil.test" | "none"

/** Only an allowed origin is named, caches are told, and the `Vary` of the app stays. */
export const corsOrigins = (
  origin: Origin,
  count: 0 | 1 | 2,
  isPreflight: boolean,
  vary: "" | "Accept" | "origin" | "*"
) => {
  const allowed = ["http://a.test", "http://b.test"].slice(0, count)
  const response = send(
    makeRequest({ method: isPreflight ? "OPTIONS" : "GET", headers: origin === "none" ? {} : { origin } }),
    Effect.succeed(HttpServerResponse.empty({ headers: vary === "" ? {} : { vary } })),
    HttpMiddleware.cors({ allowedOrigins: allowed }) as HttpMiddleware.HttpMiddleware
  )
  const named = response.headers["access-control-allow-origin"]
  if (count === 0) {
    check(named === "*", "every origin")
    return
  }
  check(named === undefined || allowed.includes(named), `the origin ${named}`)
  if (allowed.includes(origin)) check(named === origin, `${origin} isn't allowed`)
  if (origin === "http://evil.test") check(named !== origin, "an origin that isn't allowed")
  const members = response.headers.vary?.toLowerCase().split(", ") ?? []
  check(members.includes("origin") || members.includes("*"), `vary: ${response.headers.vary}`)
  if (!isPreflight && vary !== "") check(members.includes(vary.toLowerCase()), "lost the Vary of the app")
}

type Quality = "" | ";q=0" | ";q=0.5" | ";q=1.0" | "none"
type Kind = "text/html; charset=utf-8" | "image/png" | "application/problem+json"

/** An answer is only compressed with an algorithm that the client accepts, and says so. */
export const compresses = (gzip: Quality, all: Quality, type: Kind, isSmall: boolean) => {
  const accepted = [gzip === "none" ? "br;q=0" : `gzip${gzip}`, ...(all === "none" ? [] : [`*${all}`])].join(", ")
  const platform = {
    compression: {
      algorithms: new Set(["gzip"]),
      compressResponse: (response: HttpServerResponse.HttpServerResponse, algorithm: string) =>
        Effect.succeed(HttpServerResponse.setHeader(response, "content-encoding", algorithm))
    }
  } as unknown as HttpPlatform.HttpPlatform["Service"]
  const response = send(
    makeRequest({ headers: { "accept-encoding": accepted } }),
    Effect.succeed(HttpServerResponse.text("text", { contentType: type })),
    (app) =>
      Effect.provideService(
        HttpMiddleware.compression({ minSize: isSmall ? 5 : 4 })(app),
        HttpPlatform.HttpPlatform,
        platform
      )
  )
  const isAccepted = gzip === "none" ? all !== "none" && all !== ";q=0" : gzip !== ";q=0"
  const isCompressed = response.headers["content-encoding"] === "gzip"
  check(isCompressed === (isAccepted && type !== "image/png" && !isSmall), `${accepted}: ${isCompressed}`)
  if (type !== "image/png" && !isCompressed) check(response.headers.vary === "Accept-Encoding", "Vary")
}
