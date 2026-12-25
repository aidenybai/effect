// @mutant Cache.ts :: return exit && exit._tag === "Success" => return exit
// @mutant Cache.ts :: MutableHashMap.clear(self.map) => void 0
import * as Cache from "effect/Cache"
import { makeCacheModel, timeToLive } from "./CacheModel.ts"
import { make } from "./make.ts"

// Every order of three operations on two keys.
const model = makeCacheModel({
  steps: 3,
  make: (world, lookup) => {
    const cache = make(world, Cache.makeWith(lookup, { capacity: 4, timeToLive }))
    return {
      get: (key) => Cache.get(cache, key),
      getOption: (key) => Cache.getOption(cache, key),
      getSuccess: (key) => Cache.getSuccess(cache, key),
      set: (key, value) => Cache.set(cache, key, value),
      has: (key) => Cache.has(cache, key),
      invalidate: (key) => Cache.invalidate(cache, key),
      invalidateWhen: (key, predicate) => Cache.invalidateWhen(cache, key, predicate),
      refresh: (key) => Cache.refresh(cache, key),
      invalidateAll: Cache.invalidateAll(cache),
      size: Cache.size(cache),
      keys: Cache.keys(cache),
      values: Cache.values(cache),
      entries: Cache.entries(cache)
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
