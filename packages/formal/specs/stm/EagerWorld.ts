import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

export class EagerWorld extends World {
  /**
   * Starts a fiber that yields before every operation, as a fiber of the default scheduler can once it has used up its
   * budget. Other fibers and interruptions then arrive between any two operations of the engine itself.
   */
  forkEager<A, E>(effect: Effect.Effect<A, E>): Fiber.Fiber<A, E> {
    return Effect.runForkWith(this.context)(effect, { scheduler: { ...this.scheduler, shouldYield: () => true } })
  }
}
