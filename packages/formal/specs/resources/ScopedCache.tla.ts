// @mutant ScopedCache.ts :: if (entry.awaiters > 0 || fiber === undefined || Deferred.isDoneUnsafe(entry.deferred)) return effect.void => void 0
// @mutant ScopedCache.ts :: return Scope.close(scope, exit) => return effect.void
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as MutableHashMap from "effect/MutableHashMap"
import * as Scope from "effect/Scope"
import * as ScopedCache from "effect/ScopedCache"
import { makeLookupModel } from "./LookupModel.ts"
import { Tracker } from "./Tracker.ts"

// Three callers of one key, whose lookup opens a resource and then waits.
const resources = new Tracker(3)
const scope = Scope.makeUnsafe()
let read: () => Fiber.Fiber<unknown, unknown> | undefined = () => undefined
const model = makeLookupModel({
  callers: 3,
  interruptions: 1,
  make: (lookup) =>
    Effect.map(
      Scope.provide(
        ScopedCache.make({ lookup: (_: "key") => Effect.andThen(resources.acquire(), lookup), capacity: 2 }),
        scope
      ),
      (cache) => {
        read = () => {
          if (cache.state._tag === "Closed") return undefined
          const entry = MutableHashMap.get(cache.state.map, "key")
          return entry._tag === "Some" ? entry.value.fiber : undefined
        }
        return {
          calls: [ScopedCache.get(cache, "key"), ScopedCache.get(cache, "key"), ScopedCache.get(cache, "key")],
          invalidate: ScopedCache.invalidate(cache, "key"),
          current: read
        }
      }
    )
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

/** A resource is released once, and stays open only for the cache or for a lookup that runs. */
export const isSound = () =>
  resources.releasedOnce &&
  (model.world.tasks.length > 0 ||
    resources.phase.every((phase, id) => phase !== "open" || model.phase[id] === "running" || model.current() === id))

/** @eventually */
export const finishes = () => model.isFinished()

/** @refines ./CacheLookup.tla */
export const refinesCacheLookup = () => model.view()
