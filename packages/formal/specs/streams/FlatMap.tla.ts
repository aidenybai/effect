// @mutant Channel.ts :: : Math.max(1, concurrency) => : Math.max(1, concurrency + 1)
// @mutant Channel.ts :: return doneLatch.whenOpen(Queue.failCause(queue, cause)) => return Queue.failCause(queue, cause)
// Stream.flatMap with a concurrency of 2 over three children, of which the first has two elements.
// Every task runs in the order of the default scheduler or changes places with the next one.
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

const world = new World()
const lengths = [2, 1, 1]
let outer = 0
let begun: Array<number> = []
let ended: Array<number> = []
let pulled = [0, 0, 0]
/** Whether more children than allowed ran at once, also in the middle of a task. */
let isCrowded = false
let out: Array<readonly [number, number]> = []
let fiber: Fiber.Fiber<void> | undefined

const outerSource = Stream.fromArrays([1], [2], [3]).pipe(Stream.map((child) => {
  outer = child
  return child
}))

const child = (id: number) =>
  Stream.fromArrays(...Array.from({ length: lengths[id - 1] }, (_, index) => [index + 1] as const)).pipe(
    Stream.map((value) => {
      pulled = pulled.map((other, index) => index + 1 === id ? value : other)
      return [id, value] as const
    }),
    Stream.onStart(Effect.sync(() => {
      begun = [...begun, id]
      if (begun.length - ended.length > 2) isCrowded = true
    })),
    Stream.ensuring(Effect.sync(() => {
      ended = [...ended, id]
    }))
  )

/** @fair */
export const start = () => {
  if (fiber !== undefined) return
  fiber = world.fork(
    Stream.runForEach(Stream.flatMap(outerSource, child, { concurrency: 2, bufferSize: 1 }), (element) => {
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

export const neverAboveTheLimit = () => !isCrowded

export const finalizesOnce = () => new Set(ended).size === ended.length

export const succeeds = () => fiber?.pollUnsafe()?._tag !== "Failure"

/** @eventually */
export const finishes = () => isDone()

/** @refines ./Pool.tla */
export const refinesPool = () => {
  const taken = lengths.map((_, index) => out.filter(([id]) => id === index + 1).length)
  return {
    kind: fiber === undefined ? "none" : "flatMap",
    size: fiber === undefined ? [0, 0, 0] : lengths,
    outer,
    begun: new Set(begun),
    ended: new Set(ended),
    pulled,
    taken,
    ahead: [0, 1, 2].reduce((total, index) => total + pulled[index] - taken[index], 0),
    out,
    interrupted: false,
    done: isDone()
  }
}
