// @heap 4000
// @timeout 900
// @mutant http-api/HttpApiBuilder.ts :: if (isHandlerError(result.failure)) { => if (false) {
// @mutant http-api/HttpApiBuilder.ts :: return yield* Effect.fromResult(lastResult!) => return yield* handler
// @mutant http-api/HttpApiBuilder.ts :: const separator = decoded.indexOf(":") => const separator = decoded.lastIndexOf(":")
// @mutant http-api/HttpApiBuilder.ts :: authorization.charCodeAt(schemeLength) !== 32 || => authorization.charCodeAt(schemeLength) === 0 ||
// @mutant http-api/HttpApiBuilder.ts :: return Response.text(`Unsupported content-type: ${contentType}`, { status: 415 }) => return undefined
// @mutant http-api/internal/path.ts :: out += "(.*?)" => out += ""
// @mutant http-api/internal/securityEncode.ts :: encodeURIComponent(Redacted.value(value)) => Redacted.value(value)
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Effect from "effect/Effect"
import * as HttpApi from "effect/http-api/HttpApi"
import * as HttpApiBuilder from "effect/http-api/HttpApiBuilder"
import * as HttpApiClient from "effect/http-api/HttpApiClient"
import * as HttpApiEndpoint from "effect/http-api/HttpApiEndpoint"
import { HttpApiSchemaError } from "effect/http-api/HttpApiError"
import * as HttpApiGroup from "effect/http-api/HttpApiGroup"
import * as HttpApiMiddleware from "effect/http-api/HttpApiMiddleware"
import * as HttpApiSchema from "effect/http-api/HttpApiSchema"
import * as HttpApiSecurity from "effect/http-api/HttpApiSecurity"
import * as OpenApi from "effect/http-api/OpenApi"
import * as Cookies from "effect/http/Cookies"
import * as Headers from "effect/http/Headers"
import * as HttpClientRequest from "effect/http/HttpClientRequest"
import * as HttpRouter from "effect/http/HttpRouter"
import * as HttpServer from "effect/http/HttpServer"
import { HttpServerRequest, ParsedSearchParams } from "effect/http/HttpServerRequest"
import type * as HttpServerResponse from "effect/http/HttpServerResponse"
import * as UrlParams from "effect/http/UrlParams"
import * as Layer from "effect/Layer"
import * as Redacted from "effect/Redacted"
import * as References from "effect/References"
import * as Schema from "effect/Schema"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { check, getProblem } from "./Problems.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws share no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => getProblem()

export const isRight = () => getProblem() === ""

const world = new World()

class Denied extends Schema.TaggedError<Denied>()("Denied", { by: Schema.String }, { httpApiStatus: 401 }) {}

class Broken extends Schema.TaggedError<Broken>()("Broken", {}, { httpApiStatus: 409 }) {}

class Auth extends HttpApiMiddleware.Service<Auth>()("Auth", {
  error: Denied,
  security: {
    first: HttpApiSecurity.bearer,
    second: HttpApiSecurity.apiKey({ in: "header", key: "X-Key" }),
    third: HttpApiSecurity.basic
  }
}) {}

const Id = { id: Schema.String }
const Pair = { a: Schema.String, b: Schema.String }

const api = HttpApi.make("api").add(
  HttpApiGroup.make("group").add(
    HttpApiEndpoint.get("plain", "/plain/:id", { params: Id }),
    HttpApiEndpoint.get("suffix", "/suffix/:id:stop", { params: Id }),
    HttpApiEndpoint.get("file", "/file/:id.json", { params: Id }),
    HttpApiEndpoint.get("inner", "/inner/:id/end", { params: Id }),
    HttpApiEndpoint.get("pair", "/pair/:a/:b", { params: Pair }),
    HttpApiEndpoint.get("undeclared", "/time/12:30/:id", { params: Id }),
    HttpApiEndpoint.get("secret", "/secret", { error: Broken }).middleware(Auth),
    HttpApiEndpoint.post("body", "/body", {
      payload: [
        Schema.Struct({ a: Schema.String }),
        Schema.Struct({ b: Schema.String }).pipe(HttpApiSchema.asFormUrlEncoded()),
        Schema.String.pipe(HttpApiSchema.asText())
      ]
    })
  )
)

type Outcome = "accepts" | "denies" | "none"

/** What the handlers and the security middleware of the current request do and see. */
let outcomes: { readonly [scheme: string]: Outcome } = {}
let isBroken = false
let log: Array<string> = []

const seen = (value: unknown) =>
  Effect.sync(() => {
    log.push(JSON.stringify(value))
  })

const authenticate = (scheme: string) => (handler: Effect.Effect<HttpServerResponse.HttpServerResponse, any, any>) =>
  Effect.suspend(() => {
    log.push(scheme)
    return outcomes[scheme] === "accepts" ? handler : Effect.fail(new Denied({ by: scheme }))
  })

const router = world.sync(HttpRouter.make)

world.sync(
  Layer.buildWithScope(
    HttpApiBuilder.layer(api).pipe(
      Layer.provide(HttpApiBuilder.group(api, "group", (handlers) =>
        handlers
          .handle("plain", ({ params }) => seen(params.id))
          .handle("suffix", ({ params }) => seen(params.id))
          .handle("file", ({ params }) => seen(params.id))
          .handle("inner", ({ params }) => seen(params.id))
          .handle("pair", ({ params }) => seen([params.a, params.b]))
          .handle("undeclared", ({ params }) => seen(params.id))
          .handle("secret", () =>
            Effect.andThen(seen("handler"), Effect.suspend(() => isBroken ? new Broken() : Effect.void)))
          .handle("body", ({ payload }) =>
            seen(payload)))),
      Layer.provide(Layer.succeed(Auth, {
        first: authenticate("first"),
        second: authenticate("second"),
        third: authenticate("third")
      })),
      Layer.provide(HttpServer.layerServices),
      Layer.provide(Layer.succeed(HttpRouter.HttpRouter, router))
    ),
    Scope.makeUnsafe()
  )
)

const makeRequest = (method: string, url: string, headers: Record<string, string>, body: string) => {
  const make = (fields: Record<string, unknown>): HttpServerRequest =>
    ({ ...fields, modify: (changes: Record<string, unknown>) => make({ ...fields, ...changes }) }) as never
  return make({
    method,
    url,
    originalUrl: url,
    headers: Headers.fromInput(headers),
    text: Effect.succeed(body),
    urlParamsBody: Effect.succeed(UrlParams.fromInput(new URLSearchParams(body)))
  })
}

/** The status of the answer, with what the handlers have seen. */
const send = (method: string, url: string, headers: Record<string, string> = {}, body = "") => {
  log = []
  const exit = world.syncExit(
    Effect.scoped(
      router.asHttpEffect() as Effect.Effect<HttpServerResponse.HttpServerResponse, unknown, HttpServerRequest>
    )
      .pipe(
        Effect.provideService(HttpServerRequest, makeRequest(method, url, headers, body)),
        Effect.provideService(References.TracerEnabled, false)
      )
  )
  const found = log
  log = []
  if (exit._tag === "Success") return { status: exit.value.status, found }
  // A server answers this defect with 400.
  const [reason] = exit.cause.reasons
  return { status: reason._tag === "Die" && HttpApiSchemaError.is(reason.defect) ? 400 : String(exit), found }
}

type Text = "a" | "a b" | "\u00e9" | "%" | "%2F" | "/" | "a/b" | "?" | "#" | ":" | "+" | "&" | "..a" | "stop"

const build = HttpApiClient.urlBuilder(api).group

/** What a client puts in a path is what the handler gets. `::` isn't in here: repros/bugs/services-api-path-escaped-colon.ts. */
export const pathsAgree = (
  name: "plain" | "suffix" | "file" | "inner" | "undeclared",
  id: Text
) => {
  const url = build[name]({ params: { id } })
  const { found, status } = send("GET", url)
  check(status === 204 && found.length === 1 && found[0] === JSON.stringify(id), `${url}: ${status} ${found}`)
}

export const pairsAgree = (a: Text, b: Text) => {
  const url = build.pair({ params: { a, b } })
  const { found } = send("GET", url)
  check(found[0] === JSON.stringify([a, b]), `${url}: ${found}`)
}

/** A dot segment would leave the path, so no URL is made of it. */
export const refusesDots = (id: "." | "..") => {
  let url: string | undefined = undefined as string | undefined
  try {
    url = build.plain({ params: { id } })
  } catch {
    return
  }
  check(false, `makes ${url}`)
}

/** The document names every path of the router, with its parameters. */
export const documentsPaths = () => {
  const paths = Object.keys(OpenApi.fromApi(api).paths)
  const expected = ["/plain/{id}", "/suffix/{id}:stop", "/file/{id}.json", "/inner/{id}/end", "/pair/{a}/{b}"]
  check(expected.every((path) => paths.includes(path)), `${paths}`)
}

/**
 * The schemes are tried in order until one accepts, the handler then runs once, and its own failure isn't one of the
 * scheme: no other is tried after it. If all fail, the last failure is the answer.
 */
export const triesInOrder = (first: Outcome, second: Outcome, third: Outcome, handlerFails: boolean) => {
  outcomes = { first, second, third }
  isBroken = handlerFails
  const { found, status } = send("GET", "/secret")
  isBroken = false
  const schemes = ["first", "second", "third"]
  const index = schemes.findIndex((scheme) => outcomes[scheme] === "accepts")
  const expected = index === -1 ? schemes : [...schemes.slice(0, index + 1), `"handler"`]
  check(String(found) === String(expected), `runs ${found}`)
  check(status === (index === -1 ? 401 : handlerFails ? 409 : 204), `answers ${status}`)
}

type Secret = "" | "a" | "a b" | "a:b" | ":" | "a=b" | "a;b" | "a,b" | "%41" | "\u00e9" | "a&b" | "\"a\""

const decode = <S extends HttpApiSecurity.HttpApiSecurity>(
  security: S,
  request: HttpClientRequest.HttpClientRequest
) => {
  const query: Record<string, string> = {}
  for (const [key, value] of request.urlParams.params) {
    query[key] = Redacted.isRedacted(value) ? String(Redacted.value(value)) : String(value)
  }
  const make = makeRequest("GET", "/", request.headers as Record<string, string>, "")
  return world.sync(
    HttpApiBuilder.securityDecode(security).pipe(
      Effect.provideService(
        HttpServerRequest,
        Object.assign(make, { cookies: Cookies.parseHeader(request.headers.cookie ?? "") })
      ),
      Effect.provideService(ParsedSearchParams, query)
    )
  )
}

/** The server reads the credential that the client sent. */
export const credentialsAgree = (
  kind: "bearer" | "header" | "query" | "cookie",
  secret: Secret,
  isRepeated: boolean
) => {
  const security = kind === "bearer" ? HttpApiSecurity.bearer : HttpApiSecurity.apiKey({ in: kind, key: "X-Key" })
  const encode = HttpApiClient.securityEncode(security, Redacted.make(secret))
  const start = HttpClientRequest.get("/", { headers: { cookie: "X-Key-2=other; b=c" } })
  const got = decode(
    security,
    encode(isRepeated ? HttpApiClient.securityEncode(start, security, Redacted.make("old")) : start)
  )
  check(Redacted.value(got) === secret, `${kind}: ${Redacted.value(got)}`)
}

/** Only the first colon ends the user name. */
export const passwordsAgree = (username: "" | "a" | "a b" | "\u00e9", password: Secret) => {
  const credential = { username, password: Redacted.make(password) }
  const got = decode(
    HttpApiSecurity.basic,
    HttpApiClient.securityEncode(HttpClientRequest.get("/"), HttpApiSecurity.basic, credential)
  )
  check(
    got.username === username && Redacted.value(got.password) === password,
    `${got.username}:${Redacted.value(got.password)}`
  )
}

/** A header with another scheme, or without a space after it, has no credential. */
export const readsScheme = (
  scheme: "Bearer" | "bearer" | "BEARER" | "Bearerx" | "Basic" | "Bear",
  space: "" | " " | "  " | "\t",
  token: "" | "t" | "t u"
) => {
  const got = decode(
    HttpApiSecurity.bearer,
    HttpClientRequest.get("/", { headers: { authorization: scheme + space + token } })
  )
  const isBearer = scheme.toLowerCase() === "bearer" && space.startsWith(" ")
  check(Redacted.value(got) === (isBearer ? token : ""), `${scheme}${space}${token}: ${Redacted.value(got)}`)
}

type Body = `{"a":"x"}` | `{"b":"x"}` | "b=x" | "a=x" | "" | "{"

/** The content type picks the schema. A body of another type is refused, not read as one that the endpoint takes. */
export const readsBody = (
  type:
    | "application/json"
    | "Application/JSON; charset=utf-8"
    | "application/x-www-form-urlencoded"
    | "text/plain"
    | "text/html"
    | undefined,
  body: Body
) => {
  const { found, status } = send("POST", "/body", type === undefined ? {} : { "content-type": type }, body)
  const kind = type === undefined ? "application/json" : type.toLowerCase().split(";")[0]
  const expected = kind === "text/html"
    ? undefined
    : kind === "text/plain"
    ? body
    : kind === "application/json"
    ? body === `{"a":"x"}` ? { a: "x" } : undefined
    : body === "b=x"
    ? { b: "x" }
    : undefined
  check(status === (kind === "text/html" ? 415 : expected === undefined ? 400 : 204), `${type} ${body}: ${status}`)
  check(
    found.length === (expected === undefined ? 0 : 1) &&
      found[0] === (expected === undefined ? undefined : JSON.stringify(expected)),
    `${found}`
  )
}
