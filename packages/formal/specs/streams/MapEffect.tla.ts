// @mutant Channel.ts :: >(concurrencyN - 2) => >(concurrencyN - 1)
// @mutant Channel.ts :: semaphore.withPermits(concurrencyN - 1)( => semaphore.withPermits(0)(
// Stream.mapEffect with a concurrency of 2 over three elements, ordered and unordered, on every
// schedule and with an interrupt at any time.
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

const world = new World()
let kind: "none" | "ordered" | "unordered" = "none"
let outer = 0
let begun: Array<number> = []
let ended: Array<number> = []
let pulled = [0, 0, 0]
/** Whether more children than allowed ran at once, also in the middle of a task. */
let isCrowded = false
let out: Array<number> = []
let interrupted = false
let fiber: Fiber.Fiber<void> | undefined

const input = Stream.fromArrays([1], [2], [3]).pipe(Stream.map((id) => {
  outer = id
  return id
}))

const effect = (id: number) =>
  Effect.sync(() => {
    begun = [...begun, id]
    if (begun.length - ended.length > 2) isCrowded = true
  }).pipe(
    Effect.andThen(Effect.yieldNow),
    Effect.andThen(Effect.sync(() => {
      pulled = pulled.map((other, index) => index + 1 === id ? 1 : other)
      return id
    })),
    Effect.ensuring(Effect.sync(() => {
      ended = [...ended, id]
    }))
  )

/** @fair */
export const start = (order: "ordered" | "unordered") => {
  if (fiber !== undefined) return
  kind = order
  fiber = world.fork(
    Stream.runForEach(
      Stream.mapEffect(input, effect, { concurrency: 2, unordered: order === "unordered" }),
      (id) => {
        out = [...out, id]
        return Effect.yieldNow
      }
    )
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

export const neverAboveTheLimit = () => !isCrowded

export const finalizesOnce = () => new Set(ended).size === ended.length

export const succeeds = () => interrupted || fiber?.pollUnsafe()?._tag !== "Failure"

/** @eventually */
export const finishes = () => isDone()

/** @refines ./Pool.tla */
export const refinesPool = () => {
  const taken = pulled.map((_, index) => out.includes(index + 1) ? 1 : 0)
  return {
    kind,
    size: pulled.map(() => fiber === undefined ? 0 : 1),
    outer,
    begun: new Set(begun),
    ended: new Set(ended),
    pulled,
    taken,
    ahead: [0, 1, 2].reduce((total, index) => total + pulled[index] - taken[index], 0),
    out: out.map((id) => [id, 1]),
    interrupted,
    done: isDone()
  }
}
