// @mutant Pool.ts :: if (item.refCount >= self.config.concurrency) { => if (item.refCount > self.config.concurrency) {
// @mutant Pool.ts :: if (state.waiters.size > 0) return wake => void 0
// @mutant Pool.ts :: item.finalizer = Effect.tap(item.finalizer, semaphore.release(1)) => yield* item.finalizer
import * as Effect from "effect/Effect"
import * as Pool from "effect/Pool"
import { makePoolModel } from "./PoolModel.ts"

// Two borrowers compete for one item, which can be invalidated, while the pool closes.
const model = makePoolModel({
  borrowers: 2,
  items: 3,
  make: (items) =>
    Pool.makeWithStrategy({
      acquire: items.acquire(Effect.yieldNow),
      min: 0,
      max: 1,
      strategy: { run: () => Effect.void, onAcquire: () => Effect.void, reclaim: () => Effect.undefined }
    })
})
// Fairness needs a `let`: see `repros/gaps/resources-fairness-without-let.tla.ts`.
let closing = false

/** @fair */
export const borrow = () => {
  model.borrow()
}

export const interrupt = (user: 0 | 1) => {
  model.interrupt(user)
}

export const invalidate = () => {
  model.invalidate(0)
}

export const close = () => {
  if (closing) return
  closing = true
  model.close()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  model.world.runTask(index)
}

export const isSound = () => model.isSound()

export const servesEverybody = () => model.isServed()

/** @eventually */
export const finishes = () => model.isFinished()

/** @refines ./Pool.tla */
export const refinesPool = () => model.view()
