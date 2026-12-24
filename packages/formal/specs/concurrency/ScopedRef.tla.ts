// Two `set`s, one of which may fail or be interrupted, while the owner's scope
// closes at any time.
// @mutant ScopedRef.ts :: yield* Scope.close(self.backing.backing.ref.current[0], Exit.void).pipe( => yield* Effect.void.pipe(
// @mutant ScopedRef.ts :: const generation = Scope.forkUnsafe((self as ScopedRefImpl<A>).scope) => const generation = Scope.makeUnsafe()
// @mutant ScopedRef.ts :: self.backing.semaphore.withPermit(effect) => effect
import type * as Fiber from "effect/Fiber"
import * as ScopedRef from "effect/ScopedRef"
import { Generations } from "./Generations.ts"

const generations = new Generations()
const ref = generations.make(ScopedRef.fromAcquire(generations.acquire))
let sets: Array<Fiber.Fiber<void, string>> = []
let interrupts = 0

export const set = () => {
  if (sets.length < 2) sets = [...sets, generations.world.fork(ScopedRef.set(ref, generations.acquire))]
}

export const failingSet = () => {
  if (sets.length < 2) sets = [...sets, generations.world.fork(ScopedRef.set(ref, generations.failingAcquire))]
}

export const interrupt = (index: 0 | 1) => {
  if (interrupts > 0 || index >= sets.length || sets[index].pollUnsafe() !== undefined) return
  interrupts++
  sets[index].interruptUnsafe()
}

export const close = () => {
  if (generations.isOpen) generations.close()
}

/** @fair */
export const run = (index: 0 | 1) => {
  generations.world.runTask(index)
}

const isIdle = () => sets.every((fiber) => fiber.pollUnsafe() !== undefined)

export const releasesOnce = () => generations.releasesOnce

export const failuresLeaveNothing = () => generations.leftovers === 0 || !isIdle()

const isReleased = () => generations.live.length === 0

/** @leadsTo isReleased */
export const isClosed = () => !generations.isOpen && !isReleased()

/** @refines ./ScopedRef.tla */
export const refinesScopedRef = () => ({
  isOpen: generations.isOpen,
  current: ScopedRef.getUnsafe(ref),
  incoming: generations.incoming(ScopedRef.getUnsafe(ref)),
  live: new Set(generations.live),
  released: new Set(generations.released),
  failed: new Set(generations.failed)
})
