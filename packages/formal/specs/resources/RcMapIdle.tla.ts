// @mutant RcMap.ts :: if (self.state._tag === "Closed" || entry.refCount > 0) return Effect.void => if (self.state._tag === "Closed") return Effect.void
// @mutant RcMap.ts :: if (entry.fiber) return Effect.void => void 0
// @mutant RcMap.ts :: entry.fiber = undefined => void 0
import * as Exit from "effect/Exit"
import * as MutableHashMap from "effect/MutableHashMap"
import * as RcMap from "effect/RcMap"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { make } from "./make.ts"
import { Tracker } from "./Tracker.ts"

// One entry with an idle time to live of 2 ms. References come and go, the entry is touched and
// invalidated, and time passes. Each step runs until nothing is left to do but wait for the timer, because
// a pause at the end of the timer can lose it: `repros/bugs/resources-rcmap-idle-timer-lost.ts`.
const world = new World()
const resources = new Tracker(1, () => world.now)
const scope = Scope.makeUnsafe()
const map = make(
  world,
  Scope.provide(RcMap.make({ lookup: (_: "key") => resources.acquire(), idleTimeToLive: 2 }), scope)
)
let borrowers: Array<Scope.Closeable> = []
let used = 0
const last = 4
// Each fiber has a new number, so the number of fibers has to have a limit.
let operations = 3

const borrow = () => {
  const borrower = Scope.makeUnsafe()
  world.fork(Scope.provide(RcMap.get(map, "key"), borrower))
  borrowers = [...borrowers, borrower]
}
borrow()
const entry = (map.state as RcMap.State.Open<"key", number, never>).map.pipe(MutableHashMap.get("key")) as any
const state: RcMap.State.Entry<number, never> = entry.value

const isPresent = () => map.state._tag === "Open" && MutableHashMap.has(map.state.map, "key")

export const get = () => {
  if (!isPresent() || borrowers.length === 2 || operations === 0) return
  operations--
  borrow()
}

export const release = () => {
  if (borrowers.length === 0) return
  // Releases have no limit of their own: there are as many as gets.
  const [borrower, ...others] = borrowers
  borrowers = others
  if (others.length === 0 && isPresent()) used = world.now
  world.fork(Scope.close(borrower, Exit.void))
}

export const touch = () => {
  if (!isPresent() || world.now === last || operations === 0) return
  operations--
  used = world.now
  world.fork(RcMap.touch(map, "key"))
}

export const invalidate = () => {
  if (!isPresent()) return
  world.fork(RcMap.invalidate(map, "key"))
}

export const pass = () => {
  if (world.now < last && (world.timers.length === 0 || world.now + 1 < world.timers[0].at)) world.now++
}

/** @fair */
export const ring = () => {
  world.runTimer()
}

export const runsAtOnce = () => world.tasks.length === 0 && world.timers.length <= 1

export const isReleasedOnce = () => resources.releasedOnce

/** @refines ./IdleTimer.tla */
export const refinesIdleTimer = () => ({
  refs: state.refCount,
  present: isPresent(),
  live: resources.phase[0] === "open",
  timer: state.fiber !== undefined,
  ringsAt: world.timers.length > 0 ? world.timers[0].at : 0,
  deadline: state.expiresAt,
  used,
  now: world.now
})
