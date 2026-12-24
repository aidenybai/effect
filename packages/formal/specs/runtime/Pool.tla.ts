// @mutant internal/effect.ts :: if (fibers!.size < concurrency) continue => if (fibers!.size <= concurrency) continue
// @mutant internal/effect.ts :: fibers ? fiberInterruptAll(fibers) : void_, => void_,
// @mutant internal/effect.ts :: state.out[index] = exit.value => state.out.push(exit.value)
// @mutant internal/effect.ts :: terminal = result => terminal = undefined
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

// No item here completes another one in its first step: with `Deferred.succeed` at the start of an
// item the pool starts an item twice, leaks one, and returns before a finalizer. See
// `repros/bugs/runtime-foreach-runs-item-twice.ts`, `runtime-foreach-leaks-sibling.ts` and
// `runtime-foreach-fails-before-cleanup.ts`.
const world = new World()
const items = [0, 1, 2]
let limit = 0
let pool: Fiber.Fiber<Array<number>, string> | undefined
let started: Array<number> = []
let ended: Array<number> = []
let hasFailed = false
let isInterrupted = false

/** An item takes a task to run, and one to clean up when it is interrupted. */
const work = (item: number, failing: number) =>
  Effect.suspend(() => {
    started = [...started, item]
    return Effect.yieldNow
  }).pipe(
    Effect.andThen(Effect.suspend(() => {
      if (item !== failing) return Effect.succeed(item * 10)
      hasFailed = true
      return Effect.fail("failed")
    })),
    Effect.onInterrupt(() => Effect.yieldNow),
    Effect.ensuring(Effect.sync(() => {
      ended = [...ended, item]
    }))
  )

/** @fair */
export const start = (concurrency: 1 | 2 | 3 | 4, failing: 0 | 1 | 2 | 3) => {
  if (pool !== undefined) return
  limit = concurrency
  pool = world.fork(
    concurrency === 1
      // A concurrency of 1 takes the sequential path, which runs an item in the fiber of the caller.
      ? Effect.forEach(items, (item) => work(item, failing))
      : Effect.forEach(items, (item) => work(item, failing), {
        concurrency: concurrency === 4 ? "unbounded" : concurrency
      })
  )
}

export const interrupt = () => {
  if (pool === undefined || isInterrupted || pool.pollUnsafe() !== undefined) return
  isInterrupted = true
  pool.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** @eventually */
export const finishes = () => pool?.pollUnsafe() !== undefined

/** The results are in the order of the items, whatever order they end in. */
export const keepsOrder = () => {
  const exit = pool?.pollUnsafe()
  if (exit === undefined || exit._tag === "Failure") return true
  return exit.value.length === 3 && exit.value.every((value, index) => value === index * 10)
}

/** The pool succeeds unless an item failed or an interrupt came before the end. */
export const keepsFailure = () => {
  const exit = pool?.pollUnsafe()
  return exit === undefined || (exit._tag === "Failure") === (hasFailed || isInterrupted)
}

const isInOrder = () => started.every((item, index) => item === index)

/** @refines ./Pool.tla */
export const refinesPool = () => ({
  limit,
  next: isInOrder() ? started.length : -1,
  running: new Set(started.filter((item) => !ended.includes(item))),
  done: new Set(ended),
  failed: hasFailed || isInterrupted,
  returned: pool?.pollUnsafe() !== undefined
})
