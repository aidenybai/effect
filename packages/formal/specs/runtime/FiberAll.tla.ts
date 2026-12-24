// @mutant internal/effect.ts :: out[i] = exit.value => out.push(exit.value)
// @mutant internal/effect.ts :: if (done === fibers.length) { => if (done >= 1) {
// @mutant internal/effect.ts :: while (exits.length < fibers.length) { => while (exits.length < 1) {
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

const world = new World()
let failing!: 0 | 1 | 2
let kind!: "awaitAll" | "joinAll" | "interruptAll"
let waiter: Fiber.Fiber<ReadonlyArray<unknown>, unknown> | undefined
let isInterrupted = false
let isEarly = false

const isDone = (fiber: Fiber.Fiber<unknown, unknown>) => fiber.pollUnsafe() !== undefined

/** Fiber `id` takes `id` tasks, and one more to clean up. */
const fibers = [1, 2].map((id) =>
  world.fork(
    (id === 1 ? Effect.yieldNow : Effect.andThen(Effect.yieldNow, Effect.yieldNow)).pipe(
      Effect.andThen(
        Effect.suspend((): Effect.Effect<number, string> => id === failing ? Effect.fail("failed") : Effect.succeed(id))
      ),
      Effect.onInterrupt(() => Effect.yieldNow)
    )
  )
)

/** @fair */
export const start = () => {
  if (waiter !== undefined) return
  const wait: Effect.Effect<ReadonlyArray<unknown>, unknown> = kind === "awaitAll"
    ? Fiber.awaitAll(fibers)
    : kind === "joinAll"
    ? Fiber.joinAll(fibers)
    : Effect.as(Fiber.interruptAll(fibers), [])
  waiter = world.fork(Effect.onExit(wait, () =>
    Effect.sync(() => {
      isEarly = !fibers.every(isDone)
    })))
}

export const interrupt = () => {
  if (waiter === undefined || isInterrupted || isDone(waiter)) return
  isInterrupted = true
  waiter.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

const isSuccess = (exit: unknown, id: number) =>
  Exit.isExit(exit) && (id === failing ? Exit.isFailure(exit) : Exit.isSuccess(exit) && exit.value === id)

/**
 * `awaitAll` and `interruptAll` wait for every fiber, and `joinAll` for every fiber or the first
 * failure. The values keep the order of the fibers.
 */
export const waitsForAll = () => {
  const exit = waiter?.pollUnsafe()
  if (exit === undefined || isInterrupted) return true
  if (exit._tag === "Failure") return kind === "joinAll" && failing !== 0 && isDone(fibers[failing - 1])
  if (isEarly) return false
  switch (kind) {
    case "awaitAll":
      return exit.value.length === 2 && isSuccess(exit.value[0], 1) && isSuccess(exit.value[1], 2)
    case "joinAll":
      return failing === 0 && exit.value.length === 2 && exit.value[0] === 1 && exit.value[1] === 2
    case "interruptAll":
      return true
  }
}

/** The end of the waiting fiber interrupts nobody, unless that is what it is for. */
export const leavesFibersAlone = () =>
  kind === "interruptAll" || fibers.every((fiber) => {
    const exit = fiber.pollUnsafe()
    return exit === undefined || !Exit.hasInterrupts(exit)
  })

/** @eventually */
export const returns = () => waiter !== undefined && isDone(waiter)
