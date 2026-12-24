// @mutant Channel.ts :: const exit = fiber.pollUnsafe() => const exit = undefined as ReturnType<typeof fiber.pollUnsafe>
// Stream.haltWhen on every schedule, with a signal that succeeds or fails at any time.
import * as Cause from "effect/Cause"
import * as Deferred from "effect/Deferred"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { source } from "./support.ts"

const world = new World()
let signal: "none" | "succeeded" | "failed" = "none"
let shown = 0
let late = 0
let closings = 0
let isInOrder = true
let deferred: Deferred.Deferred<void, string> | undefined
let fiber: Fiber.Fiber<void, string> | undefined

/** @fair */
export const start = () => {
  if (fiber !== undefined) return
  deferred = Deferred.makeUnsafe<void, string>()
  const elements = source([[1], [2], [3]]).pipe(
    Stream.ensuring(Effect.sync(() => {
      closings++
    })),
    Stream.haltWhen(Deferred.await(deferred))
  )
  fiber = world.fork(Stream.runForEach(elements, (element) => {
    shown++
    if (element !== shown) isInOrder = false
    if (signal !== "none") late++
    return Effect.yieldNow
  }))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

export const send = (how: "succeeded" | "failed") => {
  if (deferred === undefined || signal !== "none" || fiber?.pollUnsafe() !== undefined) return
  signal = how
  Deferred.doneUnsafe(deferred, how === "failed" ? Effect.fail("signal") : Effect.void)
}

let interrupted = false
export const interrupt = () => {
  if (fiber === undefined || interrupted || fiber.pollUnsafe() !== undefined) return
  interrupted = true
  fiber.interruptUnsafe()
}

const phase = () => {
  if (fiber === undefined) return "idle"
  const exit = fiber.pollUnsafe()
  if (exit === undefined) return "running"
  if (Exit.isSuccess(exit)) return "succeeded"
  return Cause.hasInterrupts(exit.cause) ? "interrupted" : "failed"
}

export const finalizesOnce = () => closings <= 1

export const keepsTheOrder = () => isInOrder

/** @eventually */
export const finishes = () => fiber?.pollUnsafe() !== undefined

/** @refines ./Halt.tla */
export const refinesHalt = () => ({
  phase: phase(),
  signal,
  shown,
  late,
  isClosed: phase() !== "idle" && phase() !== "running" && closings === 1
})
