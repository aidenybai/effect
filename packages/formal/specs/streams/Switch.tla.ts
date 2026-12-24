// @mutant Channel.ts :: switch: true => switch: false
// @mutant Channel.ts :: yield* Fiber.interrupt(fiber) => yield* Effect.void
// Stream.switchMap over two children, of which only the last one ends by itself. The outer stream yields
// between its elements, so that a new child arrives at every point of the one before.
// Every task runs in the order of the default scheduler or changes places with the next one.
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { source } from "./support.ts"

const world = new World()
let begun: Array<number> = []
let ended: Array<number> = []
let pulled = [0, 0]
/** Whether two children ran at once, also in the middle of a task. */
let isCrowded = false
let out: Array<readonly [number, number]> = []
let fiber: Fiber.Fiber<void> | undefined

const child = (id: number) =>
  source([[[id, 1] as const], [[id, 2] as const]], {
    end: id === 2 ? undefined : Effect.never,
    onPull: (index) => {
      pulled = pulled.map((other, position) => position + 1 === id ? index + 1 : other)
    }
  }).pipe(
    Stream.onStart(Effect.sync(() => {
      if (begun.length > ended.length) isCrowded = true
      begun = [...begun, id]
    })),
    Stream.ensuring(Effect.sync(() => {
      if (begun.includes(id)) ended = [...ended, id]
    }))
  )

/** @fair */
export const start = () => {
  if (fiber !== undefined) return
  fiber = world.fork(
    Stream.runForEach(Stream.switchMap(source([[1], [2]]), child, { bufferSize: 1 }), (element) => {
      out = [...out, element]
      return Effect.yieldNow
    })
  )
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

const isDone = () => fiber?.pollUnsafe() !== undefined

/** The child before has run its finalizer when the next one starts. */
export const oneAtATime = () => !isCrowded

export const finalizesOnce = () => new Set(ended).size === ended.length

export const succeeds = () => fiber?.pollUnsafe()?._tag !== "Failure"

/** @eventually */
export const finishes = () => isDone()

/** @refines ./Switch.tla */
export const refinesSwitch = () => {
  const current = begun.at(-1) ?? 0
  return {
    current,
    running: current > 0 && !ended.includes(current),
    pulled,
    taken: pulled.map((_, index) => out.filter(([id]) => id === index + 1).length),
    out,
    done: isDone()
  }
}
