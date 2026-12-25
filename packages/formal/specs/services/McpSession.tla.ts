// @heap 10000
// @mutant ai/internal/mcpStatefulRuntime.ts :: if (held) session.inFlight = 1 => if (!held) session.inFlight = 1
// @mutant ai/internal/mcpStatefulRuntime.ts :: if (existing.inFlight === 0) { => if (existing.inFlight >= 0) {
// @mutant ai/internal/mcpRuntime.ts :: stateful!.terminateSession(sessionId) => stateful!.resolveSessionId(sessionId)
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as McpProtocol from "effect/ai/McpProtocol"
import * as McpSchema from "effect/ai/McpSchema"
import * as McpServer from "effect/ai/McpServer"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Headers from "effect/http/Headers"
import * as HttpEffect from "effect/http/HttpEffect"
import * as HttpRouter from "effect/http/HttpRouter"
import { HttpServerRequest } from "effect/http/HttpServerRequest"
import type * as HttpServerResponse from "effect/http/HttpServerResponse"
import * as Layer from "effect/Layer"
import * as References from "effect/References"
import * as Scope from "effect/Scope"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5
Date.now = () => 0
let ids = 0
Object.defineProperty(globalThis, "crypto", {
  value: {
    getRandomValues: (bytes: Uint8Array) => {
      bytes.fill(0)
      bytes[15] = ++ids
      return bytes
    }
  }
})

const world = new World()

const setup = Layer.effectDiscard(Effect.gen(function*() {
  const server = yield* McpServer.McpServer
  yield* server.addTool({
    tool: new McpSchema.Tool({ name: "Wait", inputSchema: { type: "object" } }),
    annotations: Context.empty(),
    handle: () => Effect.as(Effect.yieldNow, new McpSchema.CallToolResult({ content: [] }))
  })
})).pipe(
  Layer.provideMerge(McpServer.layerHttp({
    name: "server",
    version: "1",
    path: "/mcp",
    protocols: [McpProtocol.v2025_11_25],
    allowSessionTermination: true,
    maxSessions: 1
  })),
  Layer.provideMerge(HttpRouter.layer)
)
const scope = Scope.makeUnsafe()
const withoutTracing = Effect.provideService(References.TracerEnabled, false)
const context = world.sync(Layer.buildWithScope(setup, scope).pipe(withoutTracing))
const app = Context.get(context, HttpRouter.HttpRouter).asHttpEffect()

type Request = "first" | "second" | "call" | "delete"

/** A server that keeps one session: two clients start one, and the first of them calls a tool and ends its session. */
const status = new Map<Request, number>()
const ended = new Set<Request>()
const started = new Set<Request>()
let answers = 0
let session = ""
let body = ""
let isInterrupted = false
let isDeletable = false
/** Whether the server has to know the first session. */
let isKept = false
/** What the call has to get: with `undefined` the session ended under it. */
let expected: 200 | 404 | undefined = undefined
let caller: Fiber.Fiber<void> | undefined = undefined

const isBusy = () => (started.has("first") && !ended.has("first")) || (started.has("call") && !ended.has("call"))

const initialize = {
  jsonrpc: "2.0",
  id: 1,
  method: "initialize",
  params: { protocolVersion: "2025-11-25", capabilities: {}, clientInfo: { name: "client", version: "1" } }
}
const call = { jsonrpc: "2.0", id: 2, method: "tools/call", params: { name: "Wait", arguments: {} } }

const send = (name: Request, method: "POST" | "DELETE", input: unknown, headers: Record<string, string>) => {
  started.add(name)
  const make = (fields: Record<string, unknown>): HttpServerRequest =>
    ({ ...fields, modify: (changes: Record<string, unknown>) => make({ ...fields, ...changes }) }) as never
  const handled = HttpEffect.toHandled(
    app,
    (_, response: HttpServerResponse.HttpServerResponse) =>
      Effect.gen(function*() {
        answers++
        status.set(name, response.status)
        // The session is in use until its client has the whole answer
        if (name === "first") yield* Effect.yieldNow
        if (name === "first") session = response.headers["mcp-session-id"] ?? ""
        const text = response.body._tag === "Stream"
          ? (yield* Effect.orDie(Stream.runCollect(response.body.stream))).map(toText).join("")
          : response.body._tag === "Uint8Array"
          ? toText(response.body.body)
          : ""
        if (name === "call") body = text
      })
  )
  return world.fork(handled.pipe(
    Effect.ensuring(Effect.sync(() => {
      ended.add(name)
    })),
    Effect.provideService(
      HttpServerRequest,
      make({
        method,
        url: "/mcp",
        originalUrl: "/mcp",
        headers: Headers.fromInput({
          "content-type": "application/json",
          accept: "application/json, text/event-stream",
          ...headers
        }),
        text: Effect.succeed(JSON.stringify(input))
      })
    ),
    withoutTracing
  ))
}

const toText = (bytes: Uint8Array) => new TextDecoder().decode(bytes)

export const startFirst = () => {
  if (started.has("first")) return
  isKept = true
  send("first", "POST", initialize, {})
}

export const startSecond = () => {
  if (!started.has("first") || session === "" || started.has("second")) return
  if (!isBusy()) isKept = false
  send("second", "POST", initialize, {})
}

export const startCall = () => {
  if (session === "" || started.has("call")) return
  expected = isKept ? 200 : 404
  caller = send("call", "POST", call, { "mcp-session-id": session })
}

export const startDelete = () => {
  if (session === "" || started.has("delete")) return
  isDeletable = isKept
  if (isKept && !ended.has("call")) expected = undefined
  isKept = false
  send("delete", "DELETE", null, { "mcp-session-id": session })
}

/** The client of the call goes away. */
export const interrupt = () => {
  if (caller === undefined || isInterrupted) return
  isInterrupted = true
  world.sync(Effect.sync(() => caller?.interruptUnsafe()))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

export const answersOnce = () => answers === status.size

/** A session starts, also beyond the limit, and one that ends or gives up its place is unknown from then on. */
export const answersRight = () =>
  [status.get("first") ?? 200, status.get("second") ?? 200].every((code) => code === 200) &&
  (status.get("delete") ?? (isDeletable ? 204 : 404)) === (isDeletable ? 204 : 404)

/** A session that's in use keeps its place, and its call gets a result. */
export const keepsSession = () =>
  !ended.has("call") || isInterrupted || expected === undefined ||
  (status.get("call") === expected && body.includes(`"result"`) === (expected === 200))

/** The end of a session takes its calls with it, and they get no result. */
export const endsCalls = () => !ended.has("call") || expected !== undefined || body === ""

const isAnswered = () => [...started].every((name) => ended.has(name) && (status.has(name) || isInterrupted))

/** @leadsTo isAnswered */
export const isAsked = () => started.size > 0

export const endsWhenIdle = () => !world.idle || isAnswered()
