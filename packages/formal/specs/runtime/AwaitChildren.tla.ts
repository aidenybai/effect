// @mutant internal/effect.ts :: !initialChildren.has(child) => true
// @mutant internal/effect.ts :: const awaitChildren = asVoid(fiberAwaitAll(children)) => const awaitChildren = void_
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

const world = new World()
let isFailing!: boolean
let hasOlder!: boolean
let root: Fiber.Fiber<string, string> | undefined
let ended: ReadonlyArray<number> = []
let isInterrupted = false
let isEarly = false

const child = (id: number) =>
  Effect.forkChild(Effect.onExit(Effect.yieldNow, () =>
    Effect.sync(() => {
      ended = [...ended, id]
    })))

/** An older child never ends, and `awaitAllChildren` doesn't wait for it. */
const main = Effect.gen(function*() {
  if (hasOlder) yield* Effect.forkChild(Effect.never)
  return yield* Effect.gen(function*() {
    yield* child(1)
    yield* child(2)
    return yield* (isFailing ? Effect.fail("failed") : Effect.succeed("succeeded"))
  }).pipe(
    Effect.awaitAllChildren,
    Effect.onExit(() =>
      Effect.sync(() => {
        isEarly = ended.length < 2
      })
    )
  )
})

/** @fair */
export const start = () => {
  if (root === undefined) root = world.fork(main)
}

export const interrupt = () => {
  if (root === undefined || isInterrupted || root.pollUnsafe() !== undefined) return
  isInterrupted = true
  root.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

export const waitsForChildren = () => isInterrupted || !isEarly

export const keepsExit = () => {
  const exit = root?.pollUnsafe()
  if (exit === undefined || isInterrupted) return true
  return isFailing ? Exit.isFailure(exit) && !Exit.hasInterrupts(exit) : Exit.isSuccess(exit)
}

/** An interrupt during the wait keeps the failure of the effect. */
export const keepsFailure = () => {
  const exit = root?.pollUnsafe()
  return exit === undefined || !isInterrupted || exit._tag === "Success" || !isFailing ||
    exit.cause.reasons.some((reason) => reason._tag === "Fail")
}

/** @eventually */
export const returns = () => root !== undefined && root.pollUnsafe() !== undefined
