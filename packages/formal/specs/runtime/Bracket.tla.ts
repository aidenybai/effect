// @mutant internal/effect.ts :: combineFinalizerCause(exit, eff) => exitVoid
// @mutant internal/effect.ts :: restore(use(a)) => use(a)
// @mutant internal/effect.ts :: flatMap(acquire, (a) => flatMap(restore(acquire), (a)
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

type Mode = "use" | "acquire" | "release"

const depth = 3
const world = new World()
let fiber: Fiber.Fiber<void, string> | undefined
let level = 0
let mode: Mode = "use"
let acquired = [0, 0, 0]
let released = [0, 0, 0]
let interrupts = 0

const enter = (next: Mode) =>
  Effect.sync(() => {
    mode = next
  })
const increment = (counts: Array<number>, id: number) =>
  counts.map((count, index) => index === id - 1 ? count + 1 : count)

/** Each phase of a resource takes a task of its own. */
const use = (id: number): Effect.Effect<void, string> =>
  id > depth ? Effect.yieldNow : Effect.acquireUseRelease(
    enter("acquire").pipe(
      Effect.andThen(Effect.yieldNow),
      Effect.andThen(Effect.sync(() => {
        level = id
        acquired = increment(acquired, id)
      }))
    ),
    () =>
      enter("use").pipe(Effect.andThen(Effect.yieldNow), Effect.andThen(use(id + 1)), Effect.andThen(Effect.yieldNow)),
    () =>
      enter("release").pipe(
        Effect.andThen(Effect.yieldNow),
        Effect.andThen(Effect.sync(() => {
          level = id - 1
          mode = "use"
          released = increment(released, id)
        }))
      )
  )

/** @fair */
export const start = () => {
  fiber ??= world.fork(Effect.andThen(Effect.yieldNow, use(1)))
}

export const interrupt = () => {
  if (fiber === undefined || fiber.pollUnsafe() !== undefined || interrupts === 2) return
  interrupts++
  fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

/** @eventually */
export const finishes = () => fiber?.pollUnsafe() !== undefined

/** @refines ./Bracket.tla */
export const refinesBracket = () => ({
  level,
  mode: fiber?.pollUnsafe() !== undefined ? "done" : mode,
  pending: fiber !== undefined && (fiber as any)._interruptedCause !== undefined,
  acquired: new Map(acquired.map((count, index) => [index + 1, count])),
  released: new Map(released.map((count, index) => [index + 1, count]))
})
