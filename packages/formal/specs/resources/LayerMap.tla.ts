// @mutant LayerMap.ts :: Layer.buildWithMemoMap(lookup(key), memoMap, Context.get(_, Scope.Scope)) => Layer.buildWithMemoMap(lookup(key), memoMap, Context.get(context as any, Scope.Scope))
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Layer from "effect/Layer"
import * as LayerMap from "effect/LayerMap"
import * as MutableHashMap from "effect/MutableHashMap"
import { makeRefModel } from "./RefModel.ts"

// Two users of the layer of one key, whose build takes a turn.
const Service = Context.Service<number>("Service")
const model = makeRefModel({
  users: 2,
  resources: 3,
  make: (resources) =>
    Effect.map(LayerMap.make((_: "key") => Layer.effect(Service, resources.acquire(Effect.yieldNow))), (map) => ({
      get: Effect.map(map.contextEffect("key"), Context.get(Service)),
      invalidate: map.invalidate("key"),
      isCurrent: (id) => {
        const state = map.rcMap.state
        if (state._tag === "Closed") return false
        const entry = MutableHashMap.get(state.map, "key")
        const exit = entry._tag === "Some" ? (entry.value.deferred.effect as any) : undefined
        return exit?._tag === "Success" && Context.get(exit.value as Context.Context<number>, Service) === id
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
