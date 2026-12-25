// @heap 10000
// @mutant ai/LanguageModel.ts :: toolCallSemaphore ? toolCallSemaphore.withPermit(effect) : effect => effect
// @mutant ai/LanguageModel.ts :: Array.from(pendingToolCalls, ([id, name]) => Array.from(new Map<string, string>(), ([id, name])
// @mutant ai/LanguageModel.ts :: FiberSet.join(toolCallFibers), => Effect.void,
import * as IdGenerator from "effect/ai/IdGenerator"
import * as LanguageModel from "effect/ai/LanguageModel"
import type * as Response from "effect/ai/Response"
import * as Tool from "effect/ai/Tool"
import * as Toolkit from "effect/ai/Toolkit"
import type * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Queue from "effect/Queue"
import * as Schema from "effect/Schema"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

const world = new World()

type Id = "x" | "y"
const ids: ReadonlyArray<Id> = ["x", "y"]

let provider: Queue.Queue<Response.StreamPartEncoded, Cause.Done> | undefined
let called: ReadonlyArray<Id> = []
let finish: "none" | "tool-calls" | "length" = "none"
let isOver = false
/** The handlers that run. */
const running = new Map<Id, (effect: Effect.Effect<string>) => void>()
let mostRunning = 0
let started: ReadonlyArray<Id> = []
let isBroken = false
let isInterrupted = false
/** What the reader of the stream saw, in order. */
let seen: ReadonlyArray<string> = []

const lookUp = Tool.make("lookUp", {
  parameters: Schema.Struct({ id: Schema.String }),
  success: Schema.String
})
const toolkit = Toolkit.make(lookUp)

const model = world.sync(LanguageModel.make({
  generateText: () => Effect.die("not used"),
  streamText: () =>
    Stream.unwrap(Effect.map(Queue.unbounded<Response.StreamPartEncoded, Cause.Done>(), (queue) => {
      provider = queue
      return Stream.fromQueue(queue)
    }))
}))

const handlers = toolkit.toLayer({
  lookUp: ({ id }) =>
    Effect.callback<string>((resume) => {
      started = [...started, id as Id]
      running.set(id as Id, resume)
      mostRunning = Math.max(mostRunning, running.size)
      return Effect.sync(() => {
        running.delete(id as Id)
      })
    })
})

const fiber: Fiber.Fiber<void, unknown> = world.fork(
  LanguageModel.streamText({ prompt: "p", toolkit, concurrency: 1 }).pipe(
    Stream.runForEach((part) =>
      Effect.sync(() => {
        if (part.type === "tool-call") seen = [...seen, `call ${part.id}`]
        if (part.type === "tool-result") seen = [...seen, `${part.isFailure ? "failure" : "result"} ${part.id}`]
        if (part.type === "finish") seen = [...seen, "finish"]
      })
    ),
    Effect.provide(handlers),
    Effect.provideService(LanguageModel.LanguageModel, model),
    Effect.provideService(IdGenerator.IdGenerator, { generateId: () => Effect.succeed("id") })
  )
)

const isQuiet = () => world.tasks.length === 0

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

/** The provider asks for one more tool. */
export const call = () => {
  if (provider === undefined || finish !== "none" || called.length === 2 || !isQuiet()) return
  const id = ids[called.length]
  called = [...called, id]
  Queue.offerUnsafe(provider, { type: "tool-call", id, name: "lookUp", params: { id } } as Response.StreamPartEncoded)
}

const end = (reason: "tool-calls" | "length") => {
  if (provider === undefined || finish !== "none" || !isQuiet()) return
  finish = reason
  const usage = { inputTokens: {}, outputTokens: {} }
  Queue.offerUnsafe(provider, { type: "finish", reason, usage } as unknown as Response.StreamPartEncoded)
}

/** @fair */
export const complete = () => end("tool-calls")

export const truncate = () => end("length")

/** @fair */
export const hangUp = () => {
  if (provider === undefined || finish === "none" || isOver || !isQuiet()) return
  isOver = true
  Queue.endUnsafe(provider)
}

/** @fair */
export const answer = (id: Id) => {
  const resume = running.get(id)
  running.delete(id)
  resume?.(Effect.succeed("fine"))
}

export const crash = (id: Id) => {
  const resume = running.get(id)
  if (resume === undefined) return
  running.delete(id)
  isBroken = true
  resume(Effect.die("bug"))
}

export const interrupt = () => {
  if (isInterrupted || fiber.pollUnsafe() !== undefined) return
  isInterrupted = true
  fiber.interruptUnsafe()
}

/** At most `concurrency` handlers run at once, and each call runs once. */
export const staysInBounds = () => mostRunning <= 1 && new Set(started).size === started.length

/** A result comes after its call, once, and nothing comes after the finish. */
export const answersInOrder = () =>
  seen.every((part, index) => {
    const [kind, id] = part.split(" ")
    if (kind === "finish") return index === seen.length - 1
    const isRepeated = seen.slice(0, index).some((other) => other === part)
    return !isRepeated && (kind === "call" || seen.slice(0, index).includes(`call ${id}`))
  })

/**
 * A stream that ends well leaves no call without a result, also if the answer was cut off. A crash of a handler fails
 * the stream, unless the answer was cut off: services-tool-defect-after-truncation.
 */
export const answersEveryCall = () => {
  const exit = fiber.pollUnsafe()
  if (exit?._tag !== "Success") return true
  return (!isBroken || finish === "length") && seen[seen.length - 1] === "finish" &&
    called.every((id) =>
      seen.filter((part) => part === `result ${id}` || part === `failure ${id}`).length === 1 &&
      (finish === "length" || seen.includes(`result ${id}`))
    )
}

/** No handler outlives the stream. */
export const stopsHandlers = () => fiber.pollUnsafe() === undefined || running.size === 0

/** @eventually */
export const settles = () => fiber.pollUnsafe() !== undefined
