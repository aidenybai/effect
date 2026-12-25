// @heap 10000
// @mutant socket/Socket.ts :: resume(buffer.length > 0 ? Effect.succeed(takeBuffer()) : Effect.fail(error)) => void resume
// @mutant socket/Socket.ts :: if (error === undefined) resumeWebSocket() => if (error !== undefined) resumeWebSocket()
// @mutant socket/Socket.ts :: duration: options?.openTimeout ?? 10000, => duration: options?.openTimeout ?? Infinity,
// @mutant socket/Socket.ts :: ws.removeEventListener("message", onMessage) => void 0
// @mutant socket/Socket.ts :: if (ws === undefined) return latch.whenOpen(write(chunk)) => if (ws === undefined) return Effect.void
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Socket from "effect/socket/Socket"
import { World } from "../../src/World.ts"

const highWaterMark = 2

/** Every check starts once with each: many messages on one connection, or writes across two. */
let focus!: "reads" | "writes"
const getLimits = () =>
  focus === "reads"
    ? { connections: 1, messages: 3, pulls: 3, writes: 0 }
    : { connections: 2, messages: 1, pulls: 1, writes: 2 }

type EventType = "open" | "message" | "error" | "close"
type Listener = (event: Socket.WebSocketEvent) => void

class FakeWebSocket implements Socket.WebSocketLike {
  readyState = 0
  isPaused = false
  closes = 0
  listeners: ReadonlyArray<readonly [EventType, Listener]> = []
  addEventListener(type: EventType, listener: Listener) {
    this.listeners = [...this.listeners, [type, listener]]
  }
  removeEventListener(type: EventType, listener: Listener) {
    this.listeners = this.listeners.filter((entry) => entry[0] !== type || entry[1] !== listener)
  }
  emit(type: EventType, event: Socket.WebSocketEvent) {
    for (const [name, listener] of this.listeners) {
      if (name === type) listener(event)
    }
  }
  close() {
    this.closes++
  }
  send(data: string | Uint8Array) {
    sent.push(data as string)
  }
  pause() {
    this.isPaused = true
  }
  resume() {
    this.isPaused = false
  }
}

const world = new World()
const sent: Array<string> = []
let opened: ReadonlyArray<FakeWebSocket> = []
let holder: Fiber.Fiber<never, Socket.SocketError> | undefined = undefined as
  | Fiber.Fiber<never, Socket.SocketError>
  | undefined
let reader: Socket.Reader | undefined = undefined as Socket.Reader | undefined
let hasEnded = false
let arrived = 0
let taken = 0
let isOrdered = true
let pulling: Fiber.Fiber<ReadonlyArray<string | Uint8Array>, Socket.SocketError> | undefined = undefined as
  | Fiber.Fiber<ReadonlyArray<string | Uint8Array>, Socket.SocketError>
  | undefined
let pulls = 0
let issued = 0

const socket = world.sync(
  Socket.fromWebSocket(
    Effect.acquireRelease(
      Effect.sync(() => {
        const ws = new FakeWebSocket()
        opened = [...opened, ws]
        return ws
      }),
      (ws) => Effect.sync(() => ws.close())
    ),
    { highWaterMark }
  )
)
const writer = world.sync(Effect.scoped(socket.writer))

const getSocket = () => opened[opened.length - 1]

const settle = () => {
  const exit = pulling?.pollUnsafe()
  if (exit !== undefined) {
    pulling = undefined
    if (exit._tag === "Success") {
      for (const message of exit.value) {
        taken++
        if ((message as Uint8Array)[0] !== taken) isOrdered = false
      }
    } else if (!hasEnded && taken < arrived) {
      isOrdered = false
    }
  }
  if (holder?.pollUnsafe() !== undefined) {
    holder = undefined
    reader = undefined
    hasEnded = true
  }
}

export const start = () => {
  if (holder !== undefined || opened.length === getLimits().connections) return
  hasEnded = false
  arrived = 0
  taken = 0
  holder = world.fork(
    Effect.scoped(Effect.flatMap(socket.reader, (acquired) => {
      reader = acquired
      return Effect.never
    }))
  )
}

export const open = () => {
  const ws = getSocket()
  if (holder === undefined || ws.readyState !== 0 || hasEnded) return
  ws.readyState = 1
  ws.emit("open", {})
}

export const message = () => {
  const ws = getSocket()
  if (holder === undefined || ws.readyState !== 1 || ws.isPaused || arrived === getLimits().messages) return
  arrived++
  ws.emit("message", { data: Uint8Array.of(arrived) })
  settle()
}

export const end = () => {
  const ws = getSocket()
  if (holder === undefined || ws.readyState === 3) return
  ws.readyState = 3
  hasEnded = true
  ws.emit("close", { code: 1000 })
  settle()
}

/** The connection takes too long to open. @fair */
export const expire = () => {
  world.runTimer()
  settle()
}

export const pull = () => {
  if (reader === undefined || pulling !== undefined || pulls === getLimits().pulls) return
  pulls++
  pulling = world.fork(reader.pull)
  settle()
}

export const cancelPull = () => {
  if (pulling === undefined) return
  pulling.interruptUnsafe()
  settle()
}

export const release = () => {
  if (holder === undefined) return
  holder.interruptUnsafe()
  settle()
}

export const write = () => {
  if (issued === getLimits().writes) return
  issued++
  world.fork(writer.write(String(issued)))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
  settle()
}

/** Nobody waits for ever for a connection to open. @leadsTo isSettled */
export const isOpening = () => holder !== undefined && reader === undefined

const isSettled = () => !isOpening()

export const opensOrTimesOut = () => isSettled() || world.timers.length > 0 || world.tasks.length > 0

export const readsInOrder = () => isOrdered

export const writesInOrder = () => sent.every((data, index) => data === String(index + 1))

/** Every web socket is closed once, and only the listener that swallows late errors stays. */
export const cleansUp = () =>
  opened.every((ws, index) =>
    index === opened.length - 1 && holder !== undefined
      ? ws.closes === 0
      : ws.closes === 1 && !ws.isPaused && ws.listeners.every(([type]) => type === "error") && ws.listeners.length === 1
  )

/** @refines ./WebSocketSessionTwo.tla */
export const spec = () => ({
  isReleased: holder === undefined,
  isConnected: reader !== undefined,
  hasEnded,
  isPaused: opened.length > 0 && getSocket().isPaused,
  arrived,
  taken,
  isPulling: pulling !== undefined,
  queued: issued - sent.length,
  written: sent.length
})
