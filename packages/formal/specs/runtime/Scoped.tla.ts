// @mutant internal/effect.ts :: for (let i = arr.length - 1; i >= 0; i--) { => for (let i = 0; i < arr.length; i++) {
// @mutant internal/effect.ts :: options?.interruptible ? restore(acquire) : acquire => restore(acquire)
// @mutant internal/effect.ts :: state.finalizers!.set(key, finalizer) => void 0
import * as Effect from "effect/Effect"
import type * as Exit from "effect/Exit"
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
let fails = false
let closedWith: Array<Exit.Exit<unknown, unknown>["_tag"]> = []

const enter = (next: Mode) =>
  Effect.sync(() => {
    mode = next
  })
const increment = (counts: Array<number>, id: number) =>
  counts.map((count, index) => index === id - 1 ? count + 1 : count)

/** Each phase of a resource takes a task of its own. The scope of the fiber holds them all. */
const resource = (id: number) =>
  Effect.acquireRelease(
    enter("acquire").pipe(
      Effect.andThen(Effect.yieldNow),
      Effect.andThen(Effect.suspend(() => fails && id === depth ? Effect.fail("no resource") : Effect.void)),
      Effect.andThen(Effect.sync(() => {
        level = id
        acquired = increment(acquired, id)
      }))
    ),
    (_, exit) =>
      enter("release").pipe(
        Effect.andThen(Effect.yieldNow),
        Effect.andThen(Effect.sync(() => {
          level = id - 1
          released = increment(released, id)
          closedWith = [...closedWith, exit._tag]
        }))
      )
  ).pipe(Effect.andThen(enter("use")), Effect.andThen(Effect.yieldNow))

const program = Effect.scoped(
  resource(1).pipe(Effect.andThen(resource(2)), Effect.andThen(resource(3)), Effect.andThen(Effect.yieldNow))
)

/** @fair */
export const start = (isFailing: boolean) => {
  if (fiber !== undefined) return
  fails = isFailing
  fiber = world.fork(Effect.andThen(Effect.yieldNow, program))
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

/** Every release gets the same exit: a success only if nothing went wrong before the scope closed. */
export const releasesSeeExit = () =>
  closedWith.every((tag) => tag === closedWith[0]) &&
  (!fails || closedWith.every((tag) => tag === "Failure"))

/** @refines ./Bracket.tla */
export const refinesBracket = () => ({
  level,
  mode: fiber?.pollUnsafe() !== undefined ? "done" : mode,
  pending: fiber !== undefined && (fiber as any)._interruptedCause !== undefined,
  acquired: new Map(acquired.map((count, index) => [index + 1, count])),
  released: new Map(released.map((count, index) => [index + 1, count]))
})
