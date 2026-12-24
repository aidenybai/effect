// The ways to hold permits while something runs, where a fiber may yield
// anywhere and one is interrupted.
// `withPermitsIfAvailable` starts first. Between the wake-up of a waiter and its
// next step it takes permits away, and then another waiter that fits can stay
// asleep: repros/undecided/concurrency-semaphore-waiter-sleeps-beside-permit.ts.
// @mutant Semaphore.ts :: internal.scopeAddFinalizer(scope, this.release(n)) => internal.void
// @mutant Semaphore.ts :: if (firstAvailableWaiter(self) === waiter) { => if (false) {
// @mutant Semaphore.ts :: this.releaseUnsafe(internal.getCurrentFiber()!, n) => void 0
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Semaphore from "effect/Semaphore"
import { PreemptedWorld } from "./PreemptedWorld.ts"

const world = new PreemptedWorld()
const semaphore = Semaphore.makeUnsafe(2) as Semaphore.Semaphore & { readonly taken: number }
const fibers: Array<Fiber.Fiber<unknown>> = []
let inUse = 0
let interrupts = 0
let yields = 0

const use = (permits: number) =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      inUse += permits
    }),
    () => Effect.yieldNow,
    () =>
      Effect.sync(() => {
        inUse -= permits
      })
  )

const programs = [
  semaphore.withPermitsIfAvailable(1)(use(1)),
  semaphore.withPermits(2)(use(2)),
  Effect.scoped(Effect.andThen(semaphore.takeScoped(1), use(1)))
]

/** @fair */
export const start = () => {
  if (fibers.length < programs.length) fibers.push(world.fork(programs[fibers.length]))
}

/** The fiber that runs next yields after `steps` operations. */
export const useUpBudget = (steps: 2 | 3 | 4) => {
  if (yields === 1) return
  yields++
  world.budget = steps
}

export const interrupt = (index: 0 | 1 | 2) => {
  if (interrupts > 0 || index >= fibers.length || fibers[index].pollUnsafe() !== undefined) return
  interrupts++
  fibers[index].interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2 | 3) => {
  world.runTask(index)
}

export const neverOverdrawn = () => inUse <= semaphore.taken && semaphore.taken <= 2

const isDone = () => fibers.length === programs.length && fibers.every((fiber) => fiber.pollUnsafe() !== undefined)

export const returnsEveryPermit = () => !isDone() || semaphore.taken === 0

/** @eventually */
export const finishes = () => isDone()
