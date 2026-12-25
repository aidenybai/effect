// @heap 10000
// @mutant workers/Worker.ts :: buffer.push([message, transfers]) => buffer.unshift([message, transfers])
// @mutant workers/Worker.ts :: currentPort = undefined => void 0
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
import * as Worker from "effect/workers/Worker"
import { World } from "../../src/World.ts"

const messages = 4
const runs = 2

interface Port {
  readonly postMessage: (message: readonly [0, number]) => void
}

const world = new World()
let sent = 0
const posted: Array<number> = []
let dropped = 0
let started = 0
let isStopping = false
let isReady = false
let running: Fiber.Fiber<never, unknown> | undefined = undefined as Fiber.Fiber<never, unknown> | undefined
let becomeReady = () => {}
/** The port of a run that ended gets nothing. */
let usedClosedPort = false

const platform = Worker.makePlatform<Port>()({
  setup: ({ scope, worker }) => {
    let isClosed = false
    const port: Port = {
      postMessage: (message) => {
        if (isClosed) usedClosedPort = true
        worker.postMessage(message)
      }
    }
    return Effect.as(
      Effect.acquireRelease(Effect.void, () =>
        Effect.sync(() => {
          isClosed = true
        })).pipe(Effect.provideService(Scope.Scope, scope)),
      port
    )
  },
  listen: ({ emit }) =>
    Effect.sync(() => {
      becomeReady = () => emit([0])
    })
})
const worker = world.sync(
  platform.spawn<number, number>(0).pipe(
    Effect.provideService(Worker.Spawner, () => ({
      postMessage: (message: readonly [0, number]) => {
        posted.push(message[1])
      }
    }))
  )
)

const settle = () => {
  if (running?.pollUnsafe() === undefined) return
  running = undefined
  isStopping = false
  isReady = false
  dropped = sent - posted.length
}

export const start = () => {
  if (running !== undefined || started === runs) return
  started++
  running = world.fork(worker.run(() => Effect.void))
}

/** @fair */
export const connect = () => {
  if (running === undefined || isReady || isStopping) return
  isReady = true
  becomeReady()
}

export const send = () => {
  if (sent === messages) return
  sent++
  world.sync(worker.send(sent))
}

export const stop = () => {
  if (running === undefined || isStopping) return
  isStopping = true
  running.interruptUnsafe()
  settle()
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
  settle()
}

export const inOrder = () => posted.every((message, index) => index === 0 || posted[index - 1] < message)

export const neverAfterClose = () => !usedClosedPort

const getPhase = () => {
  if (running === undefined) return "idle"
  if (isStopping) return "stopping"
  return isReady && world.tasks.length === 0 ? "ready" : "starting"
}

export const readyHasAll = () => getPhase() !== "ready" || posted.length + dropped === sent

const isStarting = () => getPhase() === "starting"

/** @leadsTo isConnected */
export const isWaiting = () => isStarting() && isReady

const isConnected = () => !isStarting()

export const idleOnceRun = () => world.tasks.length > 0 || !isReady || isConnected()

/** @refines ./WorkerSession.tla */
export const spec = () => ({
  phase: getPhase(),
  sent,
  buffered: sent - posted.length - dropped,
  posted: posted.length,
  dropped
})
