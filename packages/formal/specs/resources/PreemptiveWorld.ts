import { World } from "../../src/World.ts"

/**
 * A `World` where a fiber can also yield between two of its operations, as the
 * default scheduler makes it do when it reaches `MaxOpsBeforeYield`.
 *
 * `World` runs every task until it suspends by itself. Here a model may end one
 * run after `operations` operations, up to `preemptions` times, so that it
 * covers every place where an automatic yield can fall.
 */
export class PreemptiveWorld extends World {
  private preemptions: number
  private fuel = -1

  constructor(preemptions: number) {
    super()
    this.preemptions = preemptions
    ;(this.scheduler as any).shouldYield = () => this.fuel >= 0 && this.fuel-- === 0
  }

  /** Runs `step`, and makes the fiber it runs yield before operation `operations`. */
  preempt(operations: number, step: () => void): void {
    if (this.preemptions === 0) return
    this.fuel = operations
    step()
    // Only a run that was cut short is new: the others are covered without it.
    if (this.fuel === -1) this.preemptions--
    this.fuel = -1
  }
}
