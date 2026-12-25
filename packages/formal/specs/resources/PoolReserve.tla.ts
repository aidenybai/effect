// @mutant Pool.ts :: if (remaining > 0) { => if (false) {
// @mutant Pool.ts :: wakeWaiters(self, fiber, self.config.concurrency - poolItem.refCount) => void 0
// @mutant Pool.ts :: if (item.refCount > 0 || reservations.has(item)) used++ => if (item.refCount > 0) used++
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Pool from "effect/Pool"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { make } from "./make.ts"
import { Tracker } from "./Tracker.ts"

// Three borrowers of two items for two borrowers each, and two reservations of the first item.
const world = new World()
const items = new Tracker(2)
const poolScope = Scope.makeUnsafe()
const pool = make(
  world,
  Scope.provide(Pool.make({ acquire: items.acquire(), size: 2, concurrency: 2 }), poolScope)
)
while (world.tasks.length > 0) world.runTask(0)

const scopes = [Scope.makeUnsafe(), Scope.makeUnsafe(), Scope.makeUnsafe()]
const borrowers: Array<Fiber.Fiber<number>> = []
const reservations: Array<Scope.Closeable> = []
let returned = [false, false, false]
let isExclusive = true
let isCounted = true

const isReserved = () => reservations.some((scope) => scope.state._tag !== "Closed")
const itemOf = (user: number): number => {
  const exit = borrowers[user]?.pollUnsafe()
  return exit?._tag === "Success" && !returned[user] ? exit.value : -1
}
const usersOf = (item: number) => [0, 1, 2].filter((user) => itemOf(user) === item).length

/** `stats` agrees with who holds which item, once nothing is left to run. */
const countsItems = () => {
  if (world.tasks.length > 0) return true
  const used = [0, 1].filter((item) => usersOf(item) > 0 || item === 0 && isReserved()).length
  const waiting = borrowers.filter((fiber) => fiber.pollUnsafe() === undefined).length
  const stats = world.sync(Pool.stats(pool))
  return stats.used === used && stats.idle === 2 - used && stats.pending === waiting && stats.acquiring === 0 &&
    stats.min === 2 && stats.max === 2
}

/** Does a step, and compares what holds before and after it. */
const watch = (step: () => void) => {
  const [reserved, users] = [isReserved(), usersOf(0)]
  step()
  isExclusive = isExclusive && !(reserved && isReserved() && usersOf(0) > users)
  isCounted = isCounted && countsItems()
}

/** @fair */
export const borrow = () => {
  if (borrowers.length === 3) return
  watch(() => {
    borrowers.push(world.fork(Scope.provide(Pool.get(pool), scopes[borrowers.length])))
  })
}

/** @fair */
export const giveBack = (user: 0 | 1 | 2) => {
  if (itemOf(user) === -1) return
  returned = returned.map((other, index) => other || index === user)
  watch(() => {
    world.fork(Scope.close(scopes[user], Exit.void))
  })
}

export const reserve = () => {
  if (reservations.length === 2) return
  watch(() => {
    const scope = Scope.makeUnsafe()
    world.fork(Scope.provide(Pool.reserve(pool, 0), scope))
    reservations.push(scope)
  })
}

/** @fair */
export const release = (reservation: 0 | 1) => {
  if (reservation >= reservations.length || reservations[reservation].state._tag === "Closed") return
  watch(() => {
    world.fork(Scope.close(reservations[reservation], Exit.void))
  })
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  if (index >= world.tasks.length) return
  watch(() => {
    world.runTask(index)
  })
}

/** While an item is reserved, nobody else gets it. */
export const isReservedForOne = () => isExclusive

export const isWithinConcurrency = () => usersOf(0) <= 2 && usersOf(1) <= 2

export const isCountedByStats = () => isCounted

/** Nobody waits beside an item with room, once nothing is left to run. */
export const leavesNoRoom = () =>
  world.tasks.length > 0 || borrowers.every((fiber) => fiber.pollUnsafe() !== undefined) ||
  usersOf(1) === 2 && (isReserved() || usersOf(0) === 2)

/** @eventually */
export const finishes = () =>
  borrowers.length === 3 && world.tasks.length === 0 && returned.every((isReturned) => isReturned)
