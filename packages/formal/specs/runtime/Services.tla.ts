// @mutant internal/effect.ts :: fiber.setContext(prevContext) => fiber.setContext(nextContext)
import * as Console from "effect/Console"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as References from "effect/References"
import { World } from "../../src/World.ts"

const world = new World()
let isFailing!: boolean
let groups = 0
let timers = 0
let isOutside = false
let isRestored = true
let isInherited = true
let isIsolated = true
let fibers: ReadonlyArray<Fiber.Fiber<void, string>> = []
let isInterrupted = false

const stub = {
  group: () => {
    groups++
  },
  groupEnd: () => {
    groups--
  },
  time: () => {
    timers++
  },
  timeEnd: () => {
    timers--
  },
  log: () => {
    if (groups !== 1 || timers !== 1) isOutside = true
  }
} as unknown as Console.Console

const level = Effect.withFiber((fiber) => Effect.succeed(fiber.getRef(References.CurrentLogLevel)))

/** Logs in a group with a timer. */
const logs = Effect.andThen(Effect.yieldNow, Console.log("text")).pipe(
  Effect.andThen(Effect.suspend(() => isFailing ? Effect.fail("failed") : Effect.void)),
  Console.withTime("timer"),
  Console.withGroup({ label: "group" }),
  Effect.provideService(Console.Console, stub)
)

/** Sets a reference for a part of the fiber: a child inherits it, and the rest of the fiber doesn't. */
const references = Effect.gen(function*() {
  const before = yield* level
  const child = yield* Effect.provideService(
    Effect.gen(function*() {
      yield* Effect.yieldNow
      if ((yield* level) !== "Error") isInherited = false
      return yield* Effect.forkChild(Effect.gen(function*() {
        yield* Effect.yieldNow
        if ((yield* level) !== "Error") isInherited = false
      }))
    }),
    References.CurrentLogLevel,
    "Error"
  )
  if ((yield* level) !== before) isRestored = false
  yield* Effect.yieldNow
  if ((yield* level) !== before) isRestored = false
  yield* Effect.exit(Effect.callback<void>((resume) => Effect.sync(child.addObserver(() => resume(Effect.void)))))
})

const bystander = Effect.gen(function*() {
  yield* Effect.yieldNow
  if ((yield* level) === "Error") isIsolated = false
})

/** @fair */
export const start = () => {
  if (fibers.length === 0) fibers = [world.fork(logs), world.fork(references), world.fork(bystander)]
}

export const interrupt = () => {
  if (fibers.length === 0 || isInterrupted) return
  isInterrupted = true
  fibers[0].interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** A group and a timer end with their effect, however that ends. */
export const closesGroup = () =>
  fibers.length === 0 || fibers[0].pollUnsafe() === undefined || (groups === 0 && timers === 0)

export const logsInside = () => !isOutside

/** A reference that is provided is local to its effect, and to the children that it forks. */
export const scopesReferences = () => isRestored && isInherited && isIsolated

/** @eventually */
export const ends = () => fibers.length > 0 && fibers.every((fiber) => fiber.pollUnsafe() !== undefined)
