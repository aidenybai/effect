import { World } from "../../src/World.ts"

/** A World whose fibers also yield where the operation budget runs out. */
export class PreemptedWorld extends World {
  /** The number of operations until the running fiber must yield, or 0. */
  budget = 0
  /**
   * How many of the next operations stay in the same step as the code before
   * them, so that a model can count an operation at the moment it happens.
   */
  joined = 0

  override readonly scheduler = {
    executionMode: "async" as const,
    shouldYield: () => {
      if (this.joined > 0) {
        this.joined--
        return false
      }
      return this.budget > 0 && --this.budget === 0
    },
    makeDispatcher: () => ({
      scheduleTask: (task: () => void) => {
        this.tasks.push(task)
      },
      flush: () => {}
    })
  }
}
