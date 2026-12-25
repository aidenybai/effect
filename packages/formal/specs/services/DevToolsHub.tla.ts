// @mutant devtools/DevToolsServer.ts :: ? Queue.offer(responses, { _tag: "Pong" }) => ? Effect.void
// @mutant devtools/DevToolsServer.ts :: Effect.andThen(Queue.shutdown(requests)) => Effect.andThen(Effect.void)
import * as Cause from "effect/Cause"
import * as DevToolsServer from "effect/devtools/DevToolsServer"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Queue from "effect/Queue"
import * as Socket from "effect/socket/Socket"
import * as SocketServer from "effect/socket/SocketServer"
import { World } from "../../src/World.ts"
import { madeIn } from "./madeIn.ts"

const world = new World()
const maxSpans = 2
const maxPings = 1

let spans = 0
let pings = 0
let asks = 0
let pongs = 0
let requests = 0
let isGone = false
let isHandlerDone = false
let handled: ReadonlyArray<string> = []
let client: DevToolsServer.Client | undefined

const gone = new Socket.SocketError({ reason: new Socket.SocketCloseError({ code: 1000 }) })
const incoming = madeIn(world, Queue.unbounded<string, Socket.SocketError>())

const writeAll = (chunks: ReadonlyArray<Uint8Array | string>) =>
  Effect.sync(() => {
    for (const line of chunks.map(String).join("").split("\n")) {
      if (line.includes("Pong")) pongs++
      if (line.includes("MetricsRequest")) requests++
    }
  })

const socket = Socket.make({
  reader: Effect.succeed({ pull: Queue.takeAll(incoming), upgrade: () => Effect.die("not used") }),
  writer: Effect.succeed({ writeAll, write: (chunk) => writeAll([chunk as string]) })
})

const server = {
  address: { _tag: "TcpAddress", hostname: "h", port: 1 },
  run: (handler: (socket: Socket.Socket) => Effect.Effect<unknown>) => Effect.andThen(handler(socket), Effect.never)
} as unknown as SocketServer.SocketServer["Service"]

const fiber: Fiber.Fiber<never, SocketServer.SocketServerError> = world.fork(
  DevToolsServer.run((made) =>
    Effect.gen(function*() {
      client = made
      // Takes what comes until the client is gone.
      while (true) {
        const request = yield* Queue.take(made.queue)
        handled = handled.concat(request._tag === "Span" ? request.name : request._tag)
      }
    }).pipe(
      Effect.ensuring(Effect.sync(() => {
        isHandlerDone = true
      })),
      Effect.exit
    )
  ).pipe(Effect.provideService(SocketServer.SocketServer, server))
)

const isQuiet = () => world.tasks.length === 0

/** @fair */
export const run = () => {
  world.runTask(0)
}

const say = (line: object) => {
  if (!isGone) Queue.offerUnsafe(incoming, `${JSON.stringify(line)}\n`)
}

export const ping = () => {
  if (isGone || pings === maxPings) return
  pings++
  say({ _tag: "Ping" })
}

export const span = () => {
  if (isGone || spans === maxSpans) return
  const status = { _tag: "Started", startTime: "0" }
  const parent = { _tag: "None" }
  say({
    _tag: "Span",
    spanId: "s",
    traceId: "t",
    name: `s${spans}`,
    sampled: true,
    attributes: [],
    status,
    parent
  })
  spans++
}

export const ask = () => {
  if (client === undefined || asks === 1 || isGone) return
  asks++
  world.sync(client.send({ _tag: "MetricsRequest" }))
}

export const hangUp = () => {
  if (isGone || !isQuiet()) return
  isGone = true
  Queue.failCauseUnsafe(incoming, Cause.fail(gone))
}

/** Pings are answered by the server and never seen by the handler, which gets the spans in their order. */
export const keepsOrder = () => pongs <= pings && handled.every((name, index) => name === `s${index}`)

/** When nothing is left to do, all of it was answered. */
export const answersAll = () =>
  !isQuiet() || isGone || client === undefined ||
  (pongs === pings && handled.length === spans && requests === asks)

const isReleased = () => isHandlerDone

/** The handler doesn't wait for a client that is gone. @leadsTo isReleased */
export const isAbandoned = () => isGone && client !== undefined && !isReleased()

export const staysOpen = () => fiber.pollUnsafe() === undefined
