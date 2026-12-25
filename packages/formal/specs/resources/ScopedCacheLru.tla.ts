// @mutant ScopedCache.ts :: for (const [key, entry] of map) { => for (const [key, entry] of Array.from(map).reverse()) {
// @mutant ScopedCache.ts :: let diff = MutableHashMap.size(map) - capacity => let diff = MutableHashMap.size(map) - capacity - 1
import * as Effect from "effect/Effect"
import * as MutableHashMap from "effect/MutableHashMap"
import * as Scope from "effect/Scope"
import * as ScopedCache from "effect/ScopedCache"
import { World } from "../../src/World.ts"
import { make } from "./make.ts"

type Key = "k1" | "k2" | "k3"

// Three keys for two places. Every operation ends at once.
const world = new World()
const model = {
  cache: make(
    world,
    Scope.provide(ScopedCache.make({ lookup: (key: Key) => Effect.succeed(key), capacity: 2 }), Scope.makeUnsafe())
  ),
  last: { k1: 0, k2: 0, k3: 0 },
  clock: 0
}
let answers = true
let invalidated = false

const present = (): ReadonlyArray<Key> => {
  const { state } = model.cache
  return state._tag === "Closed" ? [] : Array.from(MutableHashMap.keys(state.map))
}

const use = (key: Key, effect: Effect.Effect<unknown>) => {
  if (model.clock === 4) return
  // `has` answers without a use.
  const has = world.fork(ScopedCache.has(model.cache, key)).pollUnsafe()
  answers = answers && has?._tag === "Success" && has.value === present().includes(key)
  model.clock++
  model.last = { ...model.last, [key]: model.clock }
  const exit = world.fork(effect).pollUnsafe()
  answers = answers && exit?._tag === "Success" && exit.value !== false
}

export const get = (key: Key) => {
  use(key, Effect.map(ScopedCache.get(model.cache, key), (value) => value === key))
}

export const getOption = (key: Key) => {
  if (present().includes(key)) use(key, ScopedCache.getOption(model.cache, key))
}

/** The docs don't say whether `set` counts as a use of a key that is in the cache. */
export const set = (key: Key) => {
  if (!present().includes(key)) use(key, ScopedCache.set(model.cache, key, key))
}

export const invalidate = (key: Key) => {
  if (invalidated) return
  invalidated = true
  world.fork(ScopedCache.invalidate(model.cache, key))
  model.last = { ...model.last, [key]: 0 }
}

export const isAnswered = () => answers

export const isBounded = () => present().length <= 2

/** @refines ./Lru.tla */
export const refinesLru = () => ({ present: new Set(present()), last: model.last, clock: model.clock })
