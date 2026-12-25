// @mutant ScopedCache.ts :: yield* Scope.close(oentry.value.scope, effect.exitVoid) => yield* effect.void
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Scope from "effect/Scope"
import * as ScopedCache from "effect/ScopedCache"
import { check } from "../../src/World.ts"
import { makeCacheModel, timeToLive } from "./CacheModel.ts"
import { run, same, show } from "./laws.ts"
import { make } from "./make.ts"

// Every order of three operations on two keys, whose lookups each open a resource.
let open: ReadonlyArray<number> = []
let opened = 0
let released = 0
const scope = Scope.makeUnsafe()
let has: Effect.Effect<boolean> = Effect.succeed(false)
const model = makeCacheModel({
  steps: 3,
  make: (world, lookup) => {
    const resource = Effect.acquireRelease(
      Effect.sync(() => {
        open = [...open, ++opened]
        return opened
      }),
      (id) =>
        Effect.sync(() => {
          released++
          open = open.filter((other) => other !== id)
        })
    )
    const cache = make(
      world,
      Scope.provide(
        ScopedCache.makeWith({
          lookup: (key: "a" | "b") => Effect.andThen(resource, lookup(key)),
          capacity: 4,
          timeToLive
        }),
        scope
      )
    )
    has = ScopedCache.has(cache, "a")
    return {
      get: (key) => ScopedCache.get(cache, key),
      getOption: (key) => ScopedCache.getOption(cache, key),
      getSuccess: (key) => ScopedCache.getSuccess(cache, key),
      set: (key, value) => ScopedCache.set(cache, key, value),
      has: (key) => ScopedCache.has(cache, key),
      invalidate: (key) => ScopedCache.invalidate(cache, key),
      invalidateWhen: (key, predicate) => ScopedCache.invalidateWhen(cache, key, predicate),
      refresh: (key) => ScopedCache.refresh(cache, key),
      invalidateAll: ScopedCache.invalidateAll(cache),
      size: ScopedCache.size(cache),
      keys: ScopedCache.keys(cache),
      values: ScopedCache.values(cache),
      entries: ScopedCache.entries(cache)
    }
  }
})

export const get = (key: "a" | "b") => {
  model.get(key)
}

export const refresh = (key: "a" | "b") => {
  model.refresh(key)
}

export const set = (key: "a" | "b") => {
  model.set(key)
}

export const invalidate = (key: "a" | "b") => {
  model.invalidate(key)
}

export const invalidateWhen = (key: "a" | "b") => {
  model.invalidateWhen(key)
}

export const invalidateAll = () => {
  model.invalidateAll()
}

export const pass = () => {
  model.pass()
}

/** The resource of a lookup is open exactly while the open cache holds its result. */
export const holdsResources = () =>
  scope.state._tag === "Closed" ||
  [...open].sort().join() === model.held().filter((value) => value !== 100).sort().join()

/** Closing the cache releases every resource once, and then a read is interrupted. */
export const close = () => {
  if (!model.isDone() || scope.state._tag === "Closed") return
  run(model.world, Scope.close(scope, Exit.void))
  check(open.length === 0 && opened === released, "a resource is open or was released twice")
  same(show(run(model.world, has)), "Interrupt")
}
