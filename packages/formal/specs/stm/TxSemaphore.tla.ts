// @mutant TxSemaphore.ts :: Effect.ensuring(restore(effect), release) => Effect.tap(restore(effect), release)
// @mutant TxSemaphore.ts :: if (permits <= 0) { => if (permits < 0) {
// @mutant Effect.ts :: if (!written) continue => if (true) continue
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as TxSemaphore from "effect/TxSemaphore"
import { World } from "../../src/World.ts"

type Id = 0 | 1 | 2

const ids = [0, 1, 2] as const
const world = new World()
const semaphore = world.sync(TxSemaphore.make(2))
const fibers: Array<Fiber.Fiber<void, string> | undefined> = [undefined, undefined, undefined]
let holders: Array<Id> = []
let interrupts = 0

const hold = (id: Id) =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      holders = holders.concat([id])
    }),
    () => Effect.andThen(Effect.yieldNow, id === 0 ? Effect.fail("failed") : Effect.void),
    () =>
      Effect.sync(() => {
        holders = holders.filter((other) => other !== id)
      })
  )

/** @fair */
export const fork = (id: Id) => {
  if (fibers[id] !== undefined) return
  fibers[id] = world.fork(
    id === 2
      ? Effect.scoped(Effect.andThen(TxSemaphore.withPermitScoped(semaphore), hold(id)))
      : TxSemaphore.withPermit(semaphore, hold(id))
  )
}

export const interrupt = (id: Id) => {
  if (interrupts > 0 || fibers[id] === undefined || fibers[id].pollUnsafe() !== undefined) return
  interrupts++
  fibers[id].interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  if (index < world.tasks.length) world.runTask(index)
}

const getPermits = () => semaphore.permitsRef.value

/** @refines ./TxSemaphore.tla */
export const refinesTxSemaphore = () => ({ permits: getPermits(), holders: new Set(holders) })

/** Success, failure and interruption all give the permit back, and nobody waits beside a free one. @eventually */
export const finishes = () =>
  ids.every((id) => fibers[id]?.pollUnsafe() !== undefined) && getPermits() === 2 &&
  semaphore.permitsRef.pending.size === 0
