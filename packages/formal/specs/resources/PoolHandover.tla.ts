// @mutant Pool.ts :: wakeWaiters(self, fiber, 1)) => wakeWaiters(self, fiber, 0))
// @mutant Pool.ts :: if (state.waiters.size > 0 && !state.waiters.has(waiter)) { => if (false) {
import * as Pool from "effect/Pool"
import { makePoolModel } from "./PoolModel.ts"

// Three borrowers take turns on one item. One of them may be interrupted.
const model = makePoolModel({
  borrowers: 3,
  items: 3,
  holds: true,
  make: (items) => Pool.make({ acquire: items.acquire(), size: 1 })
})
// Fairness needs a `let`: see `repros/gaps/resources-fairness-without-let.tla.ts`.
let interrupted = false

/** @fair */
export const borrow = () => {
  model.borrow()
}

export const interrupt = (user: 0 | 1 | 2) => {
  interrupted = true
  model.interrupt(user)
}

/** @fair */
export const finish = (user: 0 | 1 | 2) => {
  model.finish(user)
}

/** @fair */
export const run = (index: 0 | 1 | 2 | 3) => {
  model.world.runTask(index)
}

export const isSound = () => model.isSound()

export const servesEverybody = () => model.isServed()

/** A borrower that comes while others wait doesn't get the item before them. */
export const servesInOrder = () => {
  const sleeping = model.fibers.map((fiber, user) =>
    fiber.pollUnsafe() === undefined && !model.items.users.some((users) => users.includes(user))
  )
  return interrupted ||
    model.items.users.every((users) => users.every((user) => !sleeping.slice(0, user).includes(true)))
}

/** @eventually */
export const finishes = () => model.isFinished()

/** @refines ./Pool.tla */
export const refinesPool = () => model.view()

/**
 * Every task is a pending wake here, since nothing is acquired later.
 *
 * @refines ./PoolWake.tla
 */
export const refinesPoolWake = () => {
  const using = model.items.users.flat()
  return {
    asleep: new Set(
      model.fibers.flatMap((fiber, user) => fiber.pollUnsafe() === undefined && !using.includes(user) ? [user] : [])
    ),
    using: new Set(using),
    done: new Set(model.fibers.flatMap((fiber, user) => fiber.pollUnsafe() === undefined ? [] : [user])),
    free: 1 - using.length,
    wakes: model.world.tasks.length
  }
}
