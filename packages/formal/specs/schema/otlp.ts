/** Runs the real OtlpExporter against a client whose responses are actions of the model. */
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as HttpBody from "effect/http/HttpBody"
import * as HttpClient from "effect/http/HttpClient"
import type { HttpClientError } from "effect/http/HttpClientError"
import * as Logger from "effect/Logger"
import * as OtlpExporter from "effect/observability/OtlpExporter"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

type Status = "queued" | "flying" | "sent" | "lost"

interface Request {
  readonly items: ReadonlyArray<number>
  readonly respond: (effect: Effect.Effect<any>) => void
}

/** What differs between the specs. The first line of each spec sets it. */
export interface Limits {
  readonly batch: number
  readonly concurrency: number
}

const maxPushes = 3
const world = new World()
const scope = Scope.makeUnsafe()

let items: Array<Status> = []
let requests: Array<Request> = []
let batch: ReadonlyArray<number> = []
let pushes = 0
let failures = 0
// A run has one failed request or one interrupted flush, to keep the states few.
let interrupts = 0
let disabledUntil = 0

const move = (ids: ReadonlyArray<number>, status: Status) => {
  items = items.map((old, id) => ids.includes(id) ? status : old)
}

const loseQueue = () => {
  items = items.map((status) => status === "queued" ? "lost" : status)
}

const client = HttpClient.makeWith<HttpClientError, never, HttpClientError, never>(
  () =>
    Effect.suspend(() => {
      const ids = batch
      move(ids, "flying")
      return Effect.callback<any>((resume) => {
        const request: Request = { items: ids, respond: resume }
        requests = [...requests, request]
        return Effect.sync(() => {
          requests = requests.filter((other) => other !== request)
          move(ids, "lost")
        })
      })
    }),
  Effect.succeed as any
)

const flusher = world.sync(Effect.provide(Effect.service(OtlpExporter.Flusher), OtlpExporter.layerFlusher))

const context = world.context.pipe(
  Context.add(Scope.Scope, scope),
  Context.add(OtlpExporter.Flusher, flusher),
  Context.add(HttpClient.HttpClient, client),
  Context.add(Logger.CurrentLoggers, new Set())
)

const fork = <A>(effect: Effect.Effect<A, never, any>) =>
  Effect.runForkWith(context as Context.Context<any>)(effect, { scheduler: world.scheduler })

let exporter: { readonly push: (data: unknown) => void }

/** Builds the exporter. A spec calls it once, before its first action. */
export const start = (limits: Limits) => {
  exporter = (fork(OtlpExporter.make({
    url: "http://localhost/v1/logs",
    headers: undefined,
    label: "Test",
    exportInterval: 10,
    maxBatchSize: limits.batch,
    concurrency: limits.concurrency,
    shutdownTimeout: 100,
    body: (data) => {
      batch = data
      return [HttpBody.empty, Effect.void]
    }
  })).pollUnsafe() as Exit.Success<{ readonly push: (data: unknown) => void }>).value
}

let flush: Fiber.Fiber<void> | undefined
let flushed = 0
let shutdown: Fiber.Fiber<void> | undefined

const isDone = (fiber: Fiber.Fiber<void> | undefined) => fiber !== undefined && fiber.pollUnsafe() !== undefined

export const push = () => {
  pushes++
  if (isDone(shutdown) || world.now < disabledUntil) return exporter.push(undefined)
  items = [...items, "queued"]
  exporter.push(items.length - 1)
}

export const startFlush = () => {
  if (flush !== undefined || shutdown !== undefined) return
  flushed = items.length
  flush = fork(flusher.flush)
}

export const interruptFlush = () => {
  if (flush === undefined || isDone(flush) || interrupts + failures > 0) return
  interrupts++
  flush.interruptUnsafe()
}

export const respond = (index: number, status: 200 | 400) => {
  if (index >= requests.length || (status === 400 && interrupts + failures > 0)) return
  const request = requests[index]
  requests = requests.filter((other) => other !== request)
  request.respond(Effect.sync(() => {
    if (status === 200) {
      move(request.items, "sent")
    } else {
      failures++
      move(request.items, "lost")
      loseQueue()
      disabledUntil = world.now + 60_000
    }
    return { status, headers: {}, arrayBuffer: Effect.void }
  }))
}

export const startShutdown = () => {
  if (pushes === maxPushes && shutdown === undefined) shutdown = fork(Scope.close(scope, Exit.void))
}

const afterStep = () => {
  if (isDone(shutdown)) loseQueue()
}

export const runTask = (index: number) => {
  world.runTask(index)
  afterStep()
}

export const runTimer = () => {
  world.runTimer()
  afterStep()
}

/** Only a failed request or the end of the shutdown loses an item. */
export const losesNothingElse = () => failures > 0 || isDone(shutdown) || !items.includes("lost")

/** A flush doesn't need the shutdown to return: once its items settled and no task is left, it has returned. */
export const flushesReturn = () =>
  flush === undefined || isDone(flush) || world.tasks.length > 0 ||
  items.slice(0, flushed).some((status) => status === "queued" || status === "flying")

export const inFlight = (): ReadonlyArray<number> => requests.map((request) => request.items.length)

export const isSettled = () =>
  isDone(shutdown) && items.every((status) => status === "sent" || status === "lost") && world.idle

/** The variables of OtlpExporter.tla. */
export const abstraction = () => ({
  items,
  flushes: [{
    called: flush !== undefined,
    upto: flushed,
    returned: flush !== undefined && flush.pollUnsafe() !== undefined && Exit.isSuccess(flush.pollUnsafe()!)
  }]
})
