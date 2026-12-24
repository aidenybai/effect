// @mutant Cache.ts :: for (const [key] of self.map) { => for (const [key] of Array.from(self.map).reverse()) {
// @mutant Cache.ts :: let diff = MutableHashMap.size(self.map) - self.capacity => let diff = MutableHashMap.size(self.map) - self.capacity - 1
import * as Cache from "effect/Cache"
import * as Effect from "effect/Effect"
import * as MutableHashMap from "effect/MutableHashMap"
import { World } from "../../src/World.ts"
import { make } from "./make.ts"

type Key = "k1" | "k2" | "k3"

// Three keys for two places. Every operation ends at once.
const world = new World()
const model = {
  cache: make(world, Cache.make({ lookup: (key: Key) => Effect.succeed(key), capacity: 2 })),
  last: { k1: 0, k2: 0, k3: 0 },
  clock: 0
}
let answers = true
let invalidated = false

const present = (): ReadonlyArray<Key> => Array.from(MutableHashMap.keys(model.cache.map))

const use = (key: Key, effect: Effect.Effect<unknown>) => {
  if (model.clock === 4) return
  // `has` answers without a use.
  const has = world.fork(Cache.has(model.cache, key)).pollUnsafe()
  answers = answers && has?._tag === "Success" && has.value === present().includes(key)
  model.clock++
  model.last = { ...model.last, [key]: model.clock }
  const exit = world.fork(effect).pollUnsafe()
  answers = answers && exit?._tag === "Success" && exit.value !== false
}

export const get = (key: Key) => {
  use(key, Effect.map(Cache.get(model.cache, key), (value) => value === key))
}

export const getOption = (key: Key) => {
  if (present().includes(key)) use(key, Cache.getOption(model.cache, key))
}

/** The docs don't say whether `set` counts as a use of a key that is in the cache. */
export const set = (key: Key) => {
  if (!present().includes(key)) use(key, Cache.set(model.cache, key, key))
}

export const invalidate = (key: Key) => {
  if (invalidated) return
  invalidated = true
  world.fork(Cache.invalidate(model.cache, key))
  model.last = { ...model.last, [key]: 0 }
}

export const isAnswered = () => answers

export const isBounded = () => present().length <= 2

/** @refines ./Lru.tla */
export const refinesLru = () => ({ present: new Set(present()), last: model.last, clock: model.clock })
