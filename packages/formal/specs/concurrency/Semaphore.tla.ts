// @mutant Semaphore.ts :: this.taken -= n => this.taken -= 0
// @mutant Semaphore.ts :: if (self.free >= n && firstAvailableWaiter(self) === undefined) => if (true)
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Semaphore from "effect/Semaphore"
import { World } from "../../src/World.ts"

const fiberCount = 3
const world = new World()
const semaphore = Semaphore.makeUnsafe(2)
const fibers: Array<Fiber.Fiber<void>> = []
let held: Array<number> = []
let interrupts = 0

const use = (id: number) =>
  semaphore.withPermits(1)(
    Effect.acquireUseRelease(
      Effect.sync(() => {
        held = [...held, id]
      }),
      () => Effect.yieldNow,
      () =>
        Effect.sync(() => {
          held = held.filter((other) => other !== id)
        })
    )
  )

/** @fair */
export const start = () => {
  if (fibers.length < fiberCount) fibers.push(world.fork(use(fibers.length)))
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

const isDone = () => fibers.length === fiberCount && fibers.every((fiber) => fiber.pollUnsafe() !== undefined)

export const returnsEveryPermit = () => !isDone() || (semaphore as any).taken === 0

/** @eventually */
export const finishes = () => isDone()

/** @refines ./Semaphore.tla */
export const refinesSemaphore = () => ({
  taken: (semaphore as any).taken as number,
  held: new Set(held)
})
