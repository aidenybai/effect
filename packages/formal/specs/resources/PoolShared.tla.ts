// @mutant Pool.ts :: if (item.refCount >= self.config.concurrency) { => if (item.refCount > self.config.concurrency) {
// @mutant Pool.ts :: if (item.refCount < self.config.concurrency) { => if (item.refCount === 0) {
import * as Pool from "effect/Pool"
import { makePoolModel } from "./PoolModel.ts"

// Four borrowers share one item that two of them can use at once.
const model = makePoolModel({
  borrowers: 4,
  items: 2,
  holds: true,
  make: (items) => Pool.make({ acquire: items.acquire(), size: 1, concurrency: 2 })
})
// Fairness needs a `let`: see `repros/gaps/resources-fairness-without-let.tla.ts`.
let invalidated = false

/** @fair */
export const borrow = () => {
  model.borrow()
}

export const invalidate = () => {
  if (invalidated || model.items.acquired === 0) return
  invalidated = true
  model.invalidate(0)
}

/** @fair */
export const finish = (user: 0 | 1 | 2 | 3) => {
  model.finish(user)
}

/** @fair */
export const run = (index: 0 | 1 | 2 | 3) => {
  model.world.runTask(index)
}

export const isSound = () => model.isSound()

export const servesEverybody = () => model.isServed()

/** Nobody waits while no task is left and an item has room. */
export const leavesNoRoom = () =>
  model.world.tasks.length > 0 || model.pool.state.waiters.size === 0 || model.pool.state.availableHead === undefined

/** @eventually */
export const finishes = () => model.isFinished()

/** @refines ./PoolShared.tla */
export const refinesPool = () => model.view()
