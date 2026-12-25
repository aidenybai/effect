// @mutant internal/rcRef.ts :: state.refCount++ => void 0
// @mutant internal/rcRef.ts :: refCount: acquiring.awaiters, => refCount: 1,
// @mutant internal/rcRef.ts :: if (--acquiring.awaiters > 0 || self.state !== acquiring) return Effect.void => return Effect.void
import * as Effect from "effect/Effect"
import * as RcRef from "effect/RcRef"
import { makeRefModel } from "./RefModel.ts"

// Two users of one reference, whose acquisition takes a turn.
const model = makeRefModel({
  users: 2,
  resources: 3,
  make: (resources) =>
    Effect.map(RcRef.make({ acquire: resources.acquire(Effect.yieldNow) }), (ref) => ({
      get: RcRef.get(ref),
      invalidate: RcRef.invalidate(ref),
      isCurrent: (id) => (ref as any).state._tag === "Acquired" && (ref as any).state.value === id
    }))
})
let invalidated = false

/** @fair */
export const get = () => {
  model.get()
}

/** @fair */
export const finish = (user: 0 | 1) => {
  model.finish(user)
}

export const interrupt = (user: 0 | 1) => {
  model.interrupt(user)
}

export const invalidate = () => {
  if (invalidated) return
  invalidated = true
  model.invalidate()
}

export const close = () => {
  model.close()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  model.world.runTask(index)
}

export const isSound = () => model.isSound()

export const isFresh = () => model.isFresh()

export const isShared = () => model.isShared()

export const isServed = () => model.isServed()

/** @eventually */
export const finishes = () => model.isFinished()

/** @eventuallyAlways */
export const releasesEverything = () => model.isFinished() && model.resources.open === 0

/** @refines ./RefCount.tla */
export const refinesRefCount = () => model.view()
