import type * as Effect from "effect/Effect"
import type * as Exit from "effect/Exit"
import { check, type World } from "../../src/World.ts"

let hasRun = false

/** Fibers count up, so a second law would start in a new state for ever. */
export const isFirst = (): boolean => {
  if (hasRun) return false
  return hasRun = true
}

/** Runs an effect to its end, in the order of the default scheduler. */
export const run = <A, E>(world: World, effect: Effect.Effect<A, E>): Exit.Exit<A, E> => {
  const fiber = world.fork(effect)
  while (fiber.pollUnsafe() === undefined && world.runBatch()) { /* until it ends */ }
  const exit = fiber.pollUnsafe()
  if (exit === undefined) throw new Error("the effect has to end without a timer")
  return exit
}

/** The value of a success, and the reasons of a failure. */
export const show = (exit: Exit.Exit<unknown, unknown>): string =>
  exit._tag === "Success"
    ? String(exit.value)
    : exit.cause.reasons.map((reason) =>
      reason._tag === "Fail" ? `Fail(${reason.error})` : reason._tag === "Die" ? `Die(${reason.defect})` : reason._tag
    ).join()

export const same = (actual: unknown, expected: unknown): void =>
  check(String(actual) === String(expected), `${actual} instead of ${expected}`)
