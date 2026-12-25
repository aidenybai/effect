// @heap 4000
// @timeout 600
// @mutant graphql/GraphQLProtocol.ts :: yield* Deferred.await(conn.ack) => void 0
// @mutant graphql/GraphQLProtocol.ts :: Queue.failCauseUnsafe(operation.queue, Cause.fail(error)) => void 0
// @mutant graphql/GraphQLProtocol.ts :: if (--active > 0 || connection === undefined) return Effect.void => if (connection === undefined) return Effect.void
// @mutant graphql/GraphQLProtocol.ts :: duration: ackTimeout, => duration: Duration.infinity,
// @mutant graphql/GraphQLProtocol.ts :: if (connection === conn) connection = undefined => void 0
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as GraphQLProtocol from "effect/graphql/GraphQLProtocol"
import * as Headers from "effect/http/Headers"
import * as UrlParams from "effect/http/UrlParams"
import * as References from "effect/References"
import * as Scope from "effect/Scope"
import * as Socket from "effect/socket/Socket"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

type Listener = (event: Socket.WebSocketEvent) => void
type Operation = 0 | 1
type State = "new" | "waiting" | "open" | "ended" | "failed"

const world = new World()

/** The server's side of a connection. */
class FakeWebSocket implements Socket.WebSocketLike {
  readyState = 1
  hasInit = false
  hasAcknowledged = false
  isClosed = false
  /** The IDs of the operations that it runs. */
  ids: [string | undefined, string | undefined] = [undefined, undefined]
  listeners: ReadonlyArray<readonly [string, Listener]> = []
  addEventListener(type: string, listener: Listener) {
    this.listeners = [...this.listeners, [type, listener]]
  }
  removeEventListener(type: string, listener: Listener) {
    this.listeners = this.listeners.filter((entry) => entry[0] !== type || entry[1] !== listener)
  }
  emit(type: string, event: Socket.WebSocketEvent) {
    for (const [name, listener] of this.listeners) {
      if (name === type) listener(event)
    }
  }
  close() {
    this.isClosed = true
  }
  send(data: string | Uint8Array) {
    const message = JSON.parse(data as string)
    if (this.isClosed) return
    if (message.type === "connection_init") {
      if (this.hasInit) isValid = false
      this.hasInit = true
    } else if (message.type === "subscribe") {
      if (!this.hasAcknowledged) isValid = false
      this.ids[message.payload.variables.operation as Operation] = message.id
    } else if (message.type === "complete") {
      const operation = this.ids.indexOf(message.id)
      if (operation === -1) isValid = false
      else this.ids[operation] = undefined
    } else {
      isValid = false
    }
  }
}

let isValid = true
let server: FakeWebSocket | undefined = undefined as FakeWebSocket | undefined
let connections = 0
const states: [State, State] = ["new", "new"]
const sent: [number, number] = [0, 0]
const got: [number, number] = [0, 0]
type Call = Fiber.Fiber<void, unknown> | undefined
const calls: [Call, Call] = [undefined, undefined]

const constructor = (() => {
  connections++
  if (server !== undefined && !server.isClosed) isValid = false
  server = new FakeWebSocket()
  return server
}) as unknown as Socket.WebSocketConstructor["Service"]

const protocol = world.sync(
  GraphQLProtocol.makeWebSocket({ url: "ws://localhost", keepAlive: false, connectionAckTimeout: 2 }).pipe(
    Effect.provideService(Socket.WebSocketConstructor, constructor),
    Scope.provide(Scope.makeUnsafe())
  )
)

const getLink = () => server === undefined || server.isClosed ? "none" : server.hasAcknowledged ? "ready" : "opening"

const settle = () => {
  while (world.runBatch()) {
    // Everything but the server and the timers takes no time.
  }
  if (server?.isClosed === true) server = undefined
  for (const operation of [0, 1] as const) {
    const exit = calls[operation]?.pollUnsafe()
    if (exit !== undefined) {
      calls[operation] = undefined
      states[operation] = exit._tag === "Success" ? "ended" : "failed"
    } else if (calls[operation] !== undefined) {
      states[operation] = server?.ids[operation] === undefined ? "waiting" : "open"
    }
  }
}

const start = (operation: Operation) =>
  protocol.subscribe({
    kind: "subscription",
    query: "subscription { a }",
    operationName: "a",
    variables: { operation },
    headers: Headers.empty,
    urlParams: UrlParams.empty
  }).pipe(
    Stream.runForEach(({ body }) =>
      Effect.sync(() => {
        const { number, to } = body as { readonly to: Operation; readonly number: number }
        got[operation]++
        if (to !== operation || number !== got[operation]) isValid = false
      })
    ),
    Effect.provideService(References.TracerEnabled, false)
  )

export const subscribe = (operation: Operation) => {
  if (states[operation] !== "new" || (operation === 1 && states[0] === "new")) return
  calls[operation] = world.fork(start(operation))
  settle()
}

const send = (message: object) => {
  server!.emit("message", { data: JSON.stringify(message) })
  settle()
}

export const acknowledge = () => {
  if (server === undefined || server.hasAcknowledged || !server.hasInit) return
  server.hasAcknowledged = true
  send({ type: "connection_ack" })
}

export const next = (operation: Operation) => {
  const id = server?.ids[operation]
  if (id === undefined || sent[operation] === 1) return
  sent[operation]++
  send({ type: "next", id, payload: { to: operation, number: sent[operation] } })
}

export const complete = (operation: Operation) => {
  const id = server?.ids[operation]
  if (id === undefined) return
  server!.ids[operation] = undefined
  send({ type: "complete", id })
}

/** The server sends what it may not, or closes. */
export const lose = (how: "close" | "text" | "id") => {
  if (server === undefined) return
  if (how === "close") {
    server.readyState = 3
    server.emit("close", { code: 1006 })
    settle()
  } else {
    send(how === "text" ? {} : { type: "next", payload: {} })
  }
}

export const interrupt = (operation: Operation) => {
  const call = calls[operation]
  if (call === undefined) return
  calls[operation] = undefined
  call.interruptUnsafe()
  states[operation] = "ended"
  settle()
}

/** The acknowledgement takes too long. @fair */
export const expire = () => {
  if (getLink() !== "opening") return
  world.runTimer()
  settle()
}

const isAnswered = () => !states.includes("waiting")

/** @leadsTo isAnswered */
export const isWaiting = () => !isAnswered()

/** The server gets one `connection_init`, IDs that it knows, and no second connection. */
export const followsProtocol = () => isValid

/** An operation has what the server sent it when it ends, and the server has no operation that nobody wants. */
export const leavesNothing = () =>
  [0, 1].every((operation) =>
    (states[operation] !== "ended" && states[operation] !== "open" || got[operation] <= sent[operation]) &&
    (calls[operation] !== undefined || server?.ids[operation] === undefined)
  )

/** @refines ./GraphqlSocketTwo.tla */
export const spec = () => ({ link: getLink(), state: [...states] })
