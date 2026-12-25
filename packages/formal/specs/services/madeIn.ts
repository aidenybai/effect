import type * as Effect from "effect/Effect"
import type { World } from "../../src/World.ts"

/**
 * Runs an effect in a fiber of the world and returns its value. A queue keeps the scheduler of the fiber that made it,
 * and `World.sync` has the scheduler of the host, whose tasks the actions of a check don't see.
 */
export const madeIn = <A>(world: World, effect: Effect.Effect<A>): A => {
  const exit = world.fork(effect).pollUnsafe()
  if (exit?._tag !== "Success") throw new Error("it has to finish at once")
  return exit.value
}
