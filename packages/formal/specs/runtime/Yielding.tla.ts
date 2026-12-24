// @mutant Scheduler.ts :: return fiber.currentOpCount >= fiber.cache.maxOpsBeforeYield => return fiber.currentOpCount >= 2 * fiber.cache.maxOpsBeforeYield
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Scheduler from "effect/Scheduler"

const maxOps = 4

let armed: Array<() => void> = []
let operations = 0
let isOver = false
let spinner: Fiber.Fiber<void> | undefined
let other: Fiber.Fiber<void> | undefined

const scheduler = new Scheduler.MixedScheduler("async", (callback) => {
  armed = [...armed, callback]
  return () => {
    armed = armed.filter((other) => other !== callback)
  }
})

const runFork = Effect.runForkWith(Context.make(Scheduler.MaxOpsBeforeYield, maxOps))

/** Counts its operations in this turn of the host. */
const operation = Effect.sync(() => {
  operations++
  if (operations > maxOps) isOver = true
})

/** A fiber that never suspends by itself. */
export const spin = () => {
  if (spinner !== undefined) return
  operations = 0
  spinner = runFork(Effect.forever(operation, { disableYield: true }), { scheduler })
}

export const startOther = () => {
  if (other === undefined) other = runFork(Effect.yieldNow, { scheduler })
}

export const interrupt = () => {
  spinner?.interruptUnsafe()
}

/** The host runs its callbacks in order. @fair */
export const runImmediate = () => {
  const [callback] = armed
  if (callback === undefined) return
  armed = armed.slice(1)
  operations = 0
  callback()
}

/** A fiber gives way after its budget of operations. */
export const keepsBudget = () => !isOver

const isOtherDone = () => other?.pollUnsafe() !== undefined

/** An interrupt of the endless fiber doesn't reach the other one. */
export const sparesOther = () => !isOtherDone() || other!.pollUnsafe()!._tag === "Success"

/** The endless fiber can't starve another one. @leadsTo isOtherDone */
export const hasOther = () => other !== undefined
