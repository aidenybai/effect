// @mutant RcMap.ts :: if (entry.refCount > 0) { => if (false) {
// @mutant RcMap.ts :: MutableHashMap.set(state.map, key, entry) => void 0
import * as Effect from "effect/Effect"
import * as MutableHashMap from "effect/MutableHashMap"
import * as RcMap from "effect/RcMap"
import { makeRefModel } from "./RefModel.ts"

// Two users of one key, whose lookup takes a turn.
const model = makeRefModel({
  users: 2,
  resources: 3,
  make: (resources) =>
    Effect.map(RcMap.make({ lookup: (_: "key") => resources.acquire(Effect.yieldNow) }), (map) => ({
      get: RcMap.get(map, "key"),
      invalidate: RcMap.invalidate(map, "key"),
      isCurrent: (id) => {
        if (map.state._tag === "Closed") return false
        const entry = MutableHashMap.get(map.state.map, "key")
        const exit = entry._tag === "Some" ? entry.value.deferred.effect : undefined
        return (exit as any)?.value === id
      }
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
