// @mutant RcMap.ts :: MutableHashMap.size(self.state.map) >= self.capacity => MutableHashMap.size(self.state.map) > self.capacity
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as MutableHashMap from "effect/MutableHashMap"
import * as RcMap from "effect/RcMap"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { make } from "./make.ts"
import { Tracker } from "./Tracker.ts"

// Three users of two keys in a map with room for one. The lookup of the second resource fails.
const keys = ["a", "b", "a"]
const world = new World()
const resources = new Tracker(3)
const map = make(
  world,
  Scope.provide(
    RcMap.make({
      lookup: (_: string) =>
        Effect.suspend(() =>
          resources.acquired === 1 ? resources.acquireAndFail(Effect.yieldNow) : resources.acquire(Effect.yieldNow)
        ),
      capacity: 1
    }),
    Scope.makeUnsafe()
  )
)
const model = {
  fibers: [] as Array<Fiber.Fiber<void, unknown>>,
  /** Whether another key filled the map when each user came. */
  full: [] as Array<boolean>
}
let interrupted = -1

const size = () => map.state._tag === "Open" ? MutableHashMap.size(map.state.map) : 0

/** @fair */
export const get = () => {
  const user = model.fibers.length
  if (user === keys.length) return
  const key = keys[user]
  model.full = [
    ...model.full,
    map.state._tag === "Open" && size() === 1 && !MutableHashMap.has(map.state.map, key)
  ]
  model.fibers.push(world.fork(Effect.scoped(
    Effect.flatMap(RcMap.get(map, key), (id) => resources.use(id, user, Effect.yieldNow))
  )))
}

export const interrupt = (user: 0 | 1 | 2) => {
  if (interrupted >= 0 || user >= model.fibers.length || model.fibers[user].pollUnsafe() !== undefined) return
  interrupted = user
  model.fibers[user].interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

export const neverExceedsCapacity = () => size() <= 1 && resources.open <= 1

/** A user fails at once when the map is full, and otherwise only with the failure of its lookup. */
export const failsWhenFull = () =>
  model.fibers.every((fiber, user) => {
    const exit = fiber.pollUnsafe()
    if (model.full[user]) return exit?._tag === "Failure" && String(exit.cause).includes("ExceededCapacity")
    if (exit === undefined || exit._tag === "Success" || user === interrupted) return true
    return exit.cause.reasons.every((reason) => reason._tag === "Fail" && typeof reason.error === "number")
  })

export const isReleasedOnce = () => resources.releasedOnce

const isFinished = () =>
  model.fibers.length === keys.length && world.idle && model.fibers.every((fiber) => fiber.pollUnsafe() !== undefined)

/** @eventually */
export const makesRoomAgain = () => isFinished() && size() === 0 && resources.open === 0
