// @mutant Pool.ts :: : invalidatePoolItem(pool, item) => : Effect.void
// @mutant Pool.ts :: const remaining = ttlMillis - (now - created) => const remaining = ttlMillis
import * as Pool from "effect/Pool"
import { makePoolModel } from "./PoolModel.ts"

// Items leave the pool 10 ms after they were acquired, but not before their borrower returns them.
const model = makePoolModel({
  borrowers: 2,
  items: 4,
  holds: true,
  make: (items) =>
    Pool.makeWithTTL({ acquire: items.acquire(), min: 1, max: 1, timeToLive: 10, timeToLiveStrategy: "creation" })
})
const ticks = 3
let ticked = 0
let closed = false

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

export const close = () => {
  closed = true
  model.close()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  model.world.runTask(index)
}

export const isSound = () => model.isSound()

export const servesEverybody = () => model.isServed()

export const neverUsesReleasedItem = () =>
  model.items.users.every((users, id) => users.length === 0 || model.items.phase[id] === "open")

export const staysWithinSize = () =>
  model.items.phase.filter((phase, id) => phase === "open" && !model.view().broken.has(id)).length <= 1 &&
  (closed || !model.isFinished() || model.items.open >= 1)

export const replacesExpiredItems = () =>
  closed ||
  model.items.phase.every((phase, id) =>
    phase !== "open" || model.items.users[id].length > 0 || model.world.tasks.length > 0 ||
    model.world.now - model.items.openedAt[id] < 10
  )

/** @eventually */
export const finishes = () => model.isFinished()
