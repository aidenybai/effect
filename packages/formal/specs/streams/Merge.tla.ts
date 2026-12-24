// @mutant Channel.ts :: return done === 2 ? Queue.failCause(queue, cause) : Effect.void => return done === 1 ? Queue.failCause(queue, cause) : Effect.void
// @mutant Channel.ts :: return side === strategy ? Queue.failCause(queue, cause) : Effect.void => return Queue.failCause(queue, cause)
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { source } from "./support.ts"

type Side = "left" | "right"

const world = new World()
const length = { left: 2, right: 1 }
let strategy: "none" | "left" | "right" | "both" | "either" = "none"
let offered = { left: 0, right: 0 }
let out: Array<readonly [Side, number]> = []
let closed: Array<Side> = []
let complete: Array<Side> = []
let interrupted = false
let fiber: Fiber.Fiber<void> | undefined

const isHalted = () => {
  if (strategy === "both") return complete.length === 2
  return strategy === "either" ? complete.length > 0 : complete.includes(strategy as Side)
}

// Bug repros/bugs/streams-interrupt-when-keeps-pulling.ts: a merge that has halted keeps pulling its
// sources until the consumer notices, so only what a side does before that counts.
const side = (name: Side) =>
  source(Array.from({ length: length[name] }, (_, index) => [[name, index + 1] as const]), {
    onPull: (index) => {
      if (!isHalted()) offered = { ...offered, [name]: index + 1 }
    }
  }).pipe(
    Stream.onExit((exit) =>
      Effect.sync(() => {
        closed = [...closed, name]
        if (exit._tag === "Success" && !isHalted()) complete = [...complete, name]
      })
    )
  )

/** @fair */
export const start = (haltStrategy: "left" | "right" | "both" | "either") => {
  if (fiber !== undefined) return
  strategy = haltStrategy
  fiber = world.fork(
    Stream.runForEach(Stream.merge(side("left"), side("right"), { haltStrategy }), (element) => {
      out = [...out, element]
      return Effect.yieldNow
    })
  )
}

export const interrupt = () => {
  if (fiber === undefined || interrupted || fiber.pollUnsafe() !== undefined) return
  interrupted = true
  fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2 | 3) => {
  world.runTask(index)
}

const isDone = () => fiber?.pollUnsafe() !== undefined

export const finalizesOnce = () => new Set(closed).size === closed.length

export const succeeds = () => interrupted || fiber?.pollUnsafe()?._tag !== "Failure"

/** @eventually */
export const finishes = () => isDone()

const taken = (name: Side) => out.filter(([other]) => other === name).length

/** @refines ./Merge.tla */
export const refinesMerge = () => ({
  strategy,
  offered,
  taken: { left: taken("left"), right: taken("right") },
  out,
  closed: new Set(closed),
  complete: new Set(complete),
  interrupted,
  done: isDone()
})
