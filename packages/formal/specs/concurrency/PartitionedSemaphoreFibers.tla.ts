// The ways to hold permits while something runs, where one fiber yields at some
// step and one is interrupted.
// @mutant PartitionedSemaphore.ts :: Effect.ensuring( => ((effect: any, _: any) => effect)(
// @mutant PartitionedSemaphore.ts :: if (Exit.isFailure(exit)) { => if (false) {
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as PartitionedSemaphore from "effect/PartitionedSemaphore"
import { PreemptedWorld } from "./PreemptedWorld.ts"

const world = new PreemptedWorld()
const semaphore = PartitionedSemaphore.makeUnsafe<number>({ permits: 2 })
const fibers: Array<Fiber.Fiber<unknown>> = []
let inUse = 0
let interrupts = 0
let yields = 0
let left: number | undefined = undefined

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
  semaphore.withPermit(1)(use(1)),
  semaphore.withPermits(2, 2)(use(2)),
  semaphore.withPermitsIfAvailable(1)(use(1))
]

/** @fair */
export const start = () => {
  if (fibers.length < programs.length) fibers.push(world.fork(programs[fibers.length]))
}

/**
 * The fiber that runs next yields after `steps` operations. After 6 it can
 * lose its permits: repros/bugs/concurrency-partitioned-semaphore-leaks-permits.ts.
 */
export const useUpBudget = (steps: 4 | 5 | 7 | 8) => {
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
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

export const neverOverdrawn = () => inUse <= 2

const isDone = () => fibers.length === programs.length && fibers.every((fiber) => fiber.pollUnsafe() !== undefined)

/** Counts the permits once everyone is done, since a check can't run an effect itself. */
export const count = () => {
  if (left === undefined && isDone()) left = world.sync(semaphore.available)
}

export const returnsEveryPermit = () => left === undefined || left === 2

/** @eventually */
export const finishes = () => isDone()
