// @mutant Pool.ts :: hasExcess && !reservations.has(item) && (oldest => !reservations.has(item) && (oldest
// @mutant Pool.ts :: : invalidatePoolItem(pool, oldest) => : Effect.never
import * as Pool from "effect/Pool"
import { makePoolModel } from "./PoolModel.ts"

// Items that nobody uses for 10 ms leave the pool, down to its minimum of one.
const model = makePoolModel({
  borrowers: 2,
  items: 3,
  holds: true,
  make: (items) => Pool.makeWithTTL({ acquire: items.acquire(), min: 1, max: 2, timeToLive: 10 })
})
const ticks = 3
let ticked = 0

/** @fair */
export const borrow = () => {
  model.borrow()
}

/** @fair */
export const finish = (user: 0 | 1) => {
  model.finish(user)
}

/** @fair */
export const tick = () => {
  if (ticked === ticks) return
  ticked++
  model.world.runTimer()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  model.world.runTask(index)
}

export const isSound = () => model.isSound()

export const servesEverybody = () => model.isServed()

export const neverUsesReleasedItem = () =>
  model.items.users.every((users, id) => users.length === 0 || model.items.phase[id] === "open")

export const staysWithinSize = () => model.items.open <= 2 && (!model.isFinished() || model.items.open >= 1)

export const shrinksToItsMinimum = () =>
  !model.isFinished() || model.world.now - model.returnedAt < 10 || model.items.open === 1

/** @eventually */
export const finishes = () => model.isFinished()
