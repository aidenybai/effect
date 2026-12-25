// @mutant internal/effect.ts :: as(sleep(duration), Option.none()) => never
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

const world = new World()
const limit = 2
let duration!: 1 | 2 | 3
let cleanup: "none" | "running" | "done" = "none"
let isEnded = false
let isInterrupted = false
let fiber: Fiber.Fiber<string, Cause.TimeoutError> | undefined

/** An effect that takes a task to clean up after an interrupt. */
const work = Effect.suspend(() => Effect.sleep(duration)).pipe(
  Effect.as("done"),
  Effect.onInterrupt(() => {
    cleanup = "running"
    return Effect.andThen(
      Effect.yieldNow,
      Effect.sync(() => {
        cleanup = "done"
      })
    )
  }),
  Effect.onExit(() =>
    Effect.sync(() => {
      isEnded = true
    })
  )
)

/** @fair */
export const start = () => {
  if (fiber === undefined) fiber = world.fork(Effect.timeout(work, limit))
}

export const interrupt = () => {
  if (fiber === undefined || isInterrupted || fiber.pollUnsafe() !== undefined) return
  isInterrupted = true
  fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** The time only moves on once every task has run. @fair */
export const passTime = () => {
  if (world.tasks.length === 0) world.runTimer()
}

const exitOf = () => fiber?.pollUnsafe()

/** The effect has ended, with its cleanup, before the timeout returns. */
export const waitsForCleanup = () => exitOf() === undefined || (isEnded && cleanup !== "running")

/** A result comes at its own time, and a timeout at the limit. */
export const keepsTime = () => {
  const exit = exitOf()
  if (exit === undefined || isInterrupted) return true
  if (exit._tag === "Success") return world.now === duration && duration <= limit
  const [reason] = exit.cause.reasons
  return world.now === limit && duration >= limit && reason._tag === "Fail" && Cause.isTimeoutError(reason.error) &&
    cleanup === (duration > limit ? "done" : cleanup)
}

/** No timer is left behind. */
export const clearsTimers = () => exitOf() === undefined || world.timers.length === 0

/** @eventually */
export const returns = () => exitOf() !== undefined
