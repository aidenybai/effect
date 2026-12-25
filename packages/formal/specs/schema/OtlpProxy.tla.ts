// @heap 10000
// @mutant observability/OtlpProxy.ts :: if (contentLength !== undefined && contentLength > Number(limit)) { => if (contentLength === undefined || contentLength > Number(limit)) {
// @mutant observability/OtlpProxy.ts :: options.urls?.[signal] ?? HttpClientRequest => HttpClientRequest
// @mutant observability/OtlpProxy.ts :: if (contentEncoding !== undefined) { => if (contentEncoding === undefined) {
// @mutant observability/OtlpProxy.ts :: contentTypes.has(contentType.split(";")[0].trim().toLowerCase()) => contentTypes.has(contentType.split(";")[0])
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that read URLs.
import "./url.ts"
import * as ByteSize from "effect/ByteSize"
import * as ConfigProvider from "effect/ConfigProvider"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import type * as Exit from "effect/Exit"
import * as HttpClient from "effect/http/HttpClient"
import * as HttpClientError from "effect/http/HttpClientError"
import type { HttpClientRequest } from "effect/http/HttpClientRequest"
import * as HttpIncomingMessage from "effect/http/HttpIncomingMessage"
import * as HttpRouter from "effect/http/HttpRouter"
import { RequestParseError } from "effect/http/HttpServerError"
import * as HttpServerRequest from "effect/http/HttpServerRequest"
import type { HttpServerResponse } from "effect/http/HttpServerResponse"
import * as Layer from "effect/Layer"
import * as OtlpProxy from "effect/observability/OtlpProxy"
import * as Scope from "effect/Scope"
import { check, World } from "../../src/World.ts"

type Answer = "ok" | "empty" | "busy" | "broken" | "silent"

interface Outcome {
  readonly status: number
  readonly response: HttpServerResponse | undefined
  readonly outbound: ReadonlyArray<HttpClientRequest>
  /** Whether the body of the request was read. */
  readonly isRead: boolean
}

const bodies = { ok: new Uint8Array([7]), empty: new Uint8Array(0), busy: new Uint8Array(0) }

/** Serves one request with a collector that gives the answer. */
const serve = (
  make: Effect.Effect<Record<string, Effect.Effect<HttpServerResponse, never, any>>, never, any>,
  signal: string,
  headers: Record<string, string>,
  size: number,
  answer: Answer
): Outcome => {
  const world = new World()
  const outbound: Array<HttpClientRequest> = []
  let isRead = false
  const client = HttpClient.makeWith<HttpClientError.HttpClientError, never, HttpClientError.HttpClientError, never>(
    (request) =>
      Effect.flatMap(request, (sent) => {
        outbound.push(sent)
        if (answer === "silent") return Effect.never
        if (answer === "broken") {
          return Effect.fail(
            new HttpClientError.HttpClientError({ reason: new HttpClientError.TransportError({ request: sent }) })
          )
        }
        return Effect.succeed({
          status: answer === "busy" ? 503 : 200,
          headers: {
            "content-type": "application/json",
            "x-secret": "1",
            ...(answer === "busy" ? { "retry-after": "9" } : {})
          },
          arrayBuffer: Effect.succeed(bodies[answer].buffer)
        } as any)
      }),
    Effect.succeed as any
  )
  const request: any = {
    method: "POST",
    url: `/v1/${signal}`,
    originalUrl: `/v1/${signal}`,
    headers,
    arrayBuffer: Effect.flatMap(Effect.service(HttpIncomingMessage.MaxBodySize), (limit) => {
      isRead = true
      return size > Number(limit)
        ? Effect.fail(new RequestParseError({ request, reason: "BodyTooLarge" }))
        : Effect.succeed(new Uint8Array(size).buffer)
    })
  }
  const context = world.context.pipe(
    Context.add(HttpClient.HttpClient, client),
    Context.add(HttpServerRequest.HttpServerRequest, request)
  ) as Context.Context<any>
  const fiber = Effect.runForkWith(context)(
    Effect.flatMap(make, (handlers) => handlers[signal]) as Effect.Effect<HttpServerResponse>,
    { scheduler: world.scheduler }
  )
  while (fiber.pollUnsafe() === undefined && (world.runBatch() || world.runTimer())) {}
  check(world.now === (answer === "silent" && outbound.length > 0 ? 10_000 : 0), `ends after ${world.now}`)
  const exit = fiber.pollUnsafe() as Exit.Exit<HttpServerResponse>
  const response = exit?._tag === "Success" ? exit.value : undefined
  return { status: response?.status ?? 0, response, outbound, isRead }
}

type ContentType =
  | "none"
  | "application/json"
  | "application/x-protobuf"
  | "Application/JSON ; charset=utf-8"
  | "text/plain"

/** Only OTLP bodies within the limit reach the collector, and its answer or its absence is the response. */
export const proxyForwardsTelemetryOnly = (
  contentType: ContentType,
  declared: "none" | "right" | "tooLarge" | "notANumber",
  size: 0 | 4 | 5,
  answer: Answer
) => {
  const length = { none: undefined, right: String(size), tooLarge: "5", notANumber: "x" }[declared]
  const headers = {
    ...(contentType === "none" ? {} : { "content-type": contentType }),
    ...(length === undefined ? {} : { "content-length": length })
  }
  const result = serve(
    OtlpProxy.make({ baseUrl: "http://collector", maxBodySize: ByteSize.bytes(4) }),
    "logs",
    headers,
    size,
    answer
  )
  const isSupported = contentType !== "none" && contentType !== "text/plain"
  const isDeclaredTooLarge = length === "5"
  const expected = !isSupported
    ? 415
    : isDeclaredTooLarge || size > 4
    ? 413
    : { ok: 200, empty: 200, busy: 503, broken: 502, silent: 504 }[answer]
  check(result.status === expected, `the status is ${result.status} instead of ${expected}`)
  const isForwarded = isSupported && !isDeclaredTooLarge && size <= 4
  check(result.outbound.length === (isForwarded ? 1 : 0), `sends ${result.outbound.length} requests`)
  check(result.isRead === (isSupported && !isDeclaredTooLarge), "reads a body that it rejects")
  if (!isForwarded) return
  const [sent] = result.outbound
  check(sent.method === "POST" && sent.url === "http://collector/v1/logs", `sends to ${sent.url}`)
  check((sent.body as any).body.length === size, "sends another body")
  check(sent.headers["content-type"] === contentType, "sends another content type")
  const response = result.response!
  check(response.headers["retry-after"] === (answer === "busy" ? "9" : undefined), "another retry-after")
  check(response.headers["x-secret"] === undefined, "a header of the collector leaks")
  if (answer === "ok") {
    check(
      (response.body as any).body[0] === 7 && (response.body as any).contentType === "application/json",
      "another body"
    )
  }
}

/** Only the headers that describe the body come from the client, and configured ones win. */
export const configuredHeadersWin = (
  signal: "logs" | "metrics" | "traces",
  isEncoded: boolean,
  configured: "none" | "authorization" | "accept-encoding" | "content-encoding",
  hasUrl: boolean
) => {
  const { outbound } = serve(
    OtlpProxy.make({
      baseUrl: "http://collector/base",
      ...(hasUrl ? { urls: { logs: "http://logs/own" } } : {}),
      ...(configured === "none" ? {} : { headers: { [configured]: "own" } })
    }),
    signal,
    {
      "content-type": "application/json",
      authorization: "client",
      cookie: "a=b",
      host: "evil",
      ...(isEncoded ? { "content-encoding": "gzip" } : {})
    },
    1,
    "ok"
  )
  const [{ headers, url }] = outbound
  check(url === (hasUrl && signal === "logs" ? "http://logs/own" : `http://collector/base/v1/${signal}`), url)
  check(headers.authorization === (configured === "authorization" ? "own" : undefined), "another authorization")
  check(headers.cookie === undefined && headers.host === undefined, "a header of the client leaks")
  check(headers["accept-encoding"] === (configured === "accept-encoding" ? "own" : "identity"), "another encoding")
  const encoding = configured === "content-encoding" ? "own" : isEncoded ? "gzip" : undefined
  check(headers["content-encoding"] === encoding, `the content encoding is ${headers["content-encoding"]}`)
}

/** The router has a route for each signal asked for, below the prefix. From variables, only signals with an endpoint. */
export const routesAreTheSignals = (
  asked: "default" | "logs" | "none",
  prefix: "none" | "/otlp",
  source: "options" | "logsEndpoint" | "baseEndpoint" | "noEndpoint"
) => {
  const world = new World()
  const router = world.sync(HttpRouter.make)
  const options = {
    ...(asked === "default" ? {} : { signals: asked === "logs" ? ["logs" as const] : [] }),
    ...(prefix === "none" ? {} : { prefix })
  }
  const env: Record<string, string> = source === "logsEndpoint"
    ? { OTEL_EXPORTER_OTLP_LOGS_ENDPOINT: "http://logs" }
    : source === "baseEndpoint"
    ? { OTEL_EXPORTER_OTLP_ENDPOINT: "http://collector" }
    : {}
  const layer = source === "options"
    ? OtlpProxy.layer({ baseUrl: "http://collector", ...options })
    : OtlpProxy.layerFromConfig(options)
  world.sync(
    Layer.buildWithScope(layer, Scope.makeUnsafe()).pipe(
      Effect.provideService(HttpRouter.HttpRouter, router),
      Effect.provideService(HttpClient.HttpClient, HttpClient.make(() => Effect.never)),
      Effect.provideService(ConfigProvider.ConfigProvider, ConfigProvider.fromEnv({ env }))
    ) as Effect.Effect<unknown>
  )
  const root = prefix === "none" ? "" : prefix
  for (const signal of ["logs", "metrics", "traces"]) {
    const request: any = {
      method: "POST",
      url: `${root}/v1/${signal}`,
      originalUrl: "",
      headers: {},
      modify: (changes: object) => ({ ...request, ...changes })
    }
    const exit = world.syncExit(Effect.provideService(
      Effect.scoped(router.asHttpEffect()) as Effect.Effect<HttpServerResponse>,
      HttpServerRequest.HttpServerRequest,
      request
    ))
    // Without a content type, a route that is there answers 415.
    const isThere = exit._tag === "Success" && exit.value.status === 415
    const isAsked = asked === "default" || (asked === "logs" && signal === "logs")
    const hasEndpoint = source === "options" || source === "baseEndpoint" ||
      (source === "logsEndpoint" && signal === "logs")
    check(isThere === (isAsked && hasEndpoint), `the route of ${signal} is ${isThere ? "" : "not "}there`)
  }
}

/**
 * The laws only change counters of ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
