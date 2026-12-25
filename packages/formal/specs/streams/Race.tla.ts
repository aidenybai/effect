// @mutant Stream.ts :: winner = exit.value[0] => winner = undefined
// Stream.race on every schedule. Both sides have up to two elements, and end or fail behind them.
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { source } from "./support.ts"

type Side = "left" | "right"
type End = "succeeded" | "failed"

const world = new World()
let length = { left: 0, right: 0 }
let last: { left: End; right: End } = { left: "succeeded", right: "succeeded" }
let winner: Side | "none" = "none"
let ended: Array<Side> = []
let out: Array<readonly [Side, number]> = []
let closed: Array<Side> = []
let fiber: Fiber.Fiber<void, string> | undefined

const side = (name: Side) =>
  source(Array.from({ length: length[name] }, (_, index) => [[name, index + 1] as const]), {
    end: last[name] === "failed" ? Effect.fail("boom") : Cause.done()
  }).pipe(Stream.onExit((exit) =>
    Effect.sync(() => {
      closed = [...closed, name]
      if (winner === "none" && !(Exit.isFailure(exit) && Cause.hasInterrupts(exit.cause))) ended = [...ended, name]
    })
  ))

/** @fair */
export const start = (left: 0 | 2, leftEnd: End, right: 0 | 1, rightEnd: End) => {
  if (fiber !== undefined) return
  length = { left, right }
  last = { left: leftEnd, right: rightEnd }
  fiber = world.fork(Stream.runForEach(Stream.race(side("left"), side("right")), (element) =>
    Effect.sync(() => {
      winner = element[0]
      out = [...out, element]
    })))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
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

export const finalizesOnce = () => new Set(closed).size === closed.length

/** @eventually */
export const finishes = () => fiber?.pollUnsafe() !== undefined

/** @refines ./Race.tla */
export const refinesRace = () => ({
  phase: phase(),
  length,
  last,
  winner,
  ended: new Set(ended),
  out,
  closed: new Set(closed)
})
