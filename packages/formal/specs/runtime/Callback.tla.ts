// @mutant internal/effect.ts :: if (cancel !== undefined) fiber._stack.push(asyncFinalizer(cancel)) => void 0
// @mutant internal/effect.ts :: if (yielded !== false) return yielded => void 0
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

const world = new World()
let fiber: Fiber.Fiber<number> | undefined
let resume: ((effect: Effect.Effect<number>) => void) | undefined
let first = 0
let hasInterrupt = false
let cleanup: "none" | "running" | "done" = "none"
let isAborted = false

/** Resumes with a value that takes a task to compute. */
const resumeWith = (value: number) => {
  if (first === 0 && !hasInterrupt) first = value
  resume!(Effect.as(Effect.yieldNow, value))
}

/** `resumesAtOnce` resumes twice from `register`. */
export const start = (resumesAtOnce: boolean) => {
  if (fiber !== undefined) return
  fiber = world.fork(Effect.callback<number>((resume_, signal) => {
    resume = resume_
    signal.addEventListener("abort", () => {
      isAborted = true
    })
    if (resumesAtOnce) {
      resumeWith(3)
      resumeWith(1)
    }
    return Effect.suspend(() => {
      cleanup = "running"
      return Effect.andThen(
        Effect.yieldNow,
        Effect.sync(() => {
          cleanup = "done"
        })
      )
    })
  }))
}

export const resumeLate = (value: 1 | 2) => {
  if (fiber !== undefined) resumeWith(value)
}

export const interrupt = () => {
  if (fiber === undefined || hasInterrupt || first !== 0) return
  hasInterrupt = true
  fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

const isOver = () => fiber?.pollUnsafe() !== undefined

/** The fiber ends with the first value, or interrupted once the cleanup is done. */
export const returnsFirst = () => {
  const exit = fiber?.pollUnsafe()
  if (exit === undefined) return true
  return exit._tag === "Success" ? exit.value === first : hasInterrupt && cleanup === "done"
}

/** The signal aborts exactly when the cleanup runs. */
export const abortsOnInterrupt = () => isAborted === (cleanup !== "none")

/** The fiber never ends before it has a reason to. */
export const endsForReason = () => !isOver() || isSettled()

/** @leadsTo isOver */
export const isSettled = () => first !== 0 || hasInterrupt

/** @refines ./Callback.tla */
export const refinesCallback = () => ({
  phase: fiber === undefined ? "registering" : first !== 0 ? "resumed" : hasInterrupt ? "interrupted" : "waiting",
  first,
  cleanup
})
