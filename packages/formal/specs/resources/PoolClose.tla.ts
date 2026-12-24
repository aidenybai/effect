// @mutant Pool.ts :: item.finalizer = Effect.tap(item.finalizer, semaphore.release(1)) => yield* item.finalizer
// @mutant Pool.ts :: for (const notify of waiters) notify() => void 0
import * as Effect from "effect/Effect"
import * as Pool from "effect/Pool"
import { makePoolModel } from "./PoolModel.ts"

// The pool closes while it starts its item and while borrowers wait for it or hold it.
const model = makePoolModel({
  borrowers: 2,
  items: 3,
  starts: true,
  make: (items) => Pool.make({ acquire: items.acquire(Effect.yieldNow), size: 1 })
})
let closed = false

/** @fair */
export const borrow = () => {
  model.borrow()
}

/** @fair */
export const close = () => {
  closed = true
  model.close()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  model.world.runTask(index)
}

export const isSound = () => model.isSound()

export const servesEverybodyBefore = () => closed || model.isServed()

/** @eventually */
export const finishes = () => model.isFinished() && model.closer !== undefined && model.items.open === 0

/** @refines ./Pool.tla */
export const refinesPool = () => model.view()
