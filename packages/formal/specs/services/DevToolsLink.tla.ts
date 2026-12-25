// @mutant devtools/DevToolsClient.ts :: yield* writable ? Fiber.await(fiber) : Fiber.interrupt(fiber) => yield* Fiber.interrupt(fiber)
// @mutant devtools/DevToolsClient.ts :: closing = true => closing = false
// @mutant devtools/DevToolsClient.ts :: setWritable(false) => setWritable(true)
import * as Cause from "effect/Cause"
import * as DevToolsClient from "effect/devtools/DevToolsClient"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Logger from "effect/Logger"
import * as Option from "effect/Option"
import * as Queue from "effect/Queue"
import * as Scope from "effect/Scope"
import * as Socket from "effect/socket/Socket"
import { World } from "../../src/World.ts"

const maxSpans = 2

const world = new World()

let connections = 0
let incoming: Queue.Queue<string, Socket.SocketError> | undefined
/** The names of the spans that the server has, in the order they came. */
let received: ReadonlyArray<string> = []
let snapshots = 0
let sent = 0
let drops = 0
let isClosing = false
let connectionsBefore = 0

const gone = new Socket.SocketError({ reason: new Socket.SocketCloseError({ code: 1006 }) })

const socket = Socket.make({
  reader: Effect.acquireRelease(
    Effect.gen(function*() {
      const queue = yield* Queue.unbounded<string, Socket.SocketError>()
      connections++
      incoming = queue
      return queue
    }),
    (queue) =>
      Effect.sync(() => {
        if (incoming === queue) incoming = undefined
        Queue.failCauseUnsafe(queue, Cause.fail(gone))
      })
  ).pipe(Effect.map((queue) => ({ pull: Queue.takeAll(queue), upgrade: () => Effect.die("not used") }))),
  writer: Effect.sync(() => {
    const writeAll = (chunks: ReadonlyArray<Uint8Array | string>) =>
      Effect.suspend(() => {
        if (incoming === undefined) return Effect.fail(gone)
        for (const line of chunks.map(String).join("").split("\n")) {
          const name = /"name":"(s\d)"/.exec(line)?.[1]
          if (name !== undefined) received = received.concat(name)
          if (line.includes("MetricsSnapshot")) snapshots++
        }
        return Effect.void
      })
    return { writeAll, write: (chunk) => writeAll([chunk as string]) }
  })
})

const scope = world.sync(Scope.make())
let client: DevToolsClient.DevToolsClient["Service"] | undefined

const fiber = world.fork(
  DevToolsClient.make.pipe(
    Effect.tap((made) =>
      Effect.sync(() => {
        client = made
      })
    ),
    Effect.provideService(Socket.Socket, socket),
    Scope.provide(scope),
    // The log has the local time, which tla-ts can't tell.
    Effect.provideService(Logger.CurrentLoggers, new Set())
  )
)
let closer: Fiber.Fiber<void> | undefined

const canAct = () => world.tasks.length === 0

/** @fair */
export const run = () => {
  world.runTask(0)
}

/** The first timer only, so that the pings every three seconds end. @fair */
export const wake = () => {
  if (canAct() && world.now < 4000) world.runTimer()
}

export const send = () => {
  if (client === undefined || isClosing || sent === maxSpans) return
  client.sendUnsafe({
    _tag: "Span",
    spanId: `${sent}`,
    traceId: "t",
    name: `s${sent}`,
    sampled: true,
    attributes: new Map(),
    status: { _tag: "Started", startTime: 0n },
    parent: Option.none()
  })
  sent++
}

/** @fair */
export const pong = () => {
  if (incoming !== undefined && client === undefined && canAct()) Queue.offerUnsafe(incoming, "{\"_tag\":\"Pong\"}\n")
}

export const drop = () => {
  if (incoming === undefined || drops === 1 || !(canAct() || isClosing)) return
  drops++
  const queue = incoming
  incoming = undefined
  Queue.failCauseUnsafe(queue, Cause.fail(gone))
}

export const close = () => {
  if (client === undefined || closer !== undefined || !canAct()) return
  isClosing = true
  connectionsBefore = connections
  closer = world.fork(Scope.close(scope, Exit.void))
}

/** The server gets the spans in their order, each once. */
export const keepsOrder = () => received.every((name, index) => index === 0 || received[index - 1] < name)

/** A client that is closed while it's connected has sent every span and a last snapshot of the metrics. */
export const drains = () =>
  closer?.pollUnsafe() === undefined || drops > 0 || connections === 0 || (received.length === sent && snapshots > 0)

/** A client that is closing doesn't connect again. */
export const staysAway = () => !isClosing || connections === connectionsBefore

/** The client starts, with a server or without. @eventually */
export const starts = () => fiber.pollUnsafe() !== undefined

const isClosed = () => closer?.pollUnsafe() !== undefined

/** @leadsTo isClosed */
export const isLeaving = () => closer !== undefined && !isClosed()
