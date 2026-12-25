import type * as Effect from "effect/Effect"
import type { World } from "../../src/World.ts"

/**
 * Runs `effect` in a fiber of the world, and returns its value.
 *
 * A pool, cache or map keeps the context it is made in, with its scheduler.
 * `World.sync` would give it the scheduler of `runSync`, so that its fibers
 * run outside of the model.
 */
export const make = <A, E>(world: World, effect: Effect.Effect<A, E>): A => {
  const exit = world.fork(effect).pollUnsafe()
  if (exit === undefined || exit._tag === "Failure") throw new Error("the effect has to succeed without a pause")
  return exit.value
}
