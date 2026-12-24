import type * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type { World } from "../../src/World.ts"

/**
 * Builds a service on the scheduler of `world`.
 *
 * `World.sync` runs an effect on a scheduler of its own. A service that keeps the context it was built with would run
 * its later fibers on that scheduler too, and `World` would never see their tasks.
 */
export const build = <A, E>(world: World, effect: Effect.Effect<A, E>): A => {
  const fiber = world.fork(effect)
  while (world.runTask(0)) { /* until it ends */ }
  const exit = fiber.pollUnsafe()
  if (exit === undefined || Exit.isFailure(exit)) throw new Error("the service wasn't built")
  return exit.value
}
