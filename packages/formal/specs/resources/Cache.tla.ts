// @mutant Cache.ts :: this.onInterrupt?.() => void 0
// @mutant Cache.ts :: if (this.awaiters > 0 || this.fiber.pollUnsafe()) return effect.void => void 0
// @mutant Cache.ts :: return effect.fiberInterrupt(this.fiber) => return effect.void
import * as Cache from "effect/Cache"
import * as Effect from "effect/Effect"
import * as MutableHashMap from "effect/MutableHashMap"
import { makeLookupModel } from "./LookupModel.ts"

// Three callers of one key. The last one only looks at what is there.
const model = makeLookupModel({
  callers: 3,
  interruptions: 3,
  make: (lookup) =>
    Effect.map(Cache.make({ lookup: (_: "key") => lookup, capacity: 2 }), (cache) => ({
      calls: [Cache.get(cache, "key"), Cache.get(cache, "key"), Cache.getOption(cache, "key")],
      invalidate: Cache.invalidate(cache, "key"),
      current: () => {
        const entry = MutableHashMap.get(cache.map, "key")
        return entry._tag === "Some" ? entry.value.fiber : undefined
      }
    }))
})
let invalidated = false

/** @fair */
export const call = () => {
  model.call()
}

/** @fair */
export const finish = (lookup: 0 | 1 | 2) => {
  model.finish(lookup, "succeed")
}

export const fail = (lookup: 0 | 1 | 2) => {
  model.finish(lookup, "fail")
}

export const interrupt = (caller: 0 | 1 | 2) => {
  model.interrupt(caller)
}

export const invalidate = () => {
  if (invalidated) return
  invalidated = true
  model.invalidate()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  model.world.runTask(index)
}

export const isAnswered = () => model.isAnswered()

export const isFresh = () => model.isFresh()

/** @eventually */
export const finishes = () => model.isFinished()

/** @refines ./CacheLookup.tla */
export const refinesCacheLookup = () => model.view()
