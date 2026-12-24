// @mutant LayerRef.ts :: Layer.CurrentMemoMap.forkOrCreate(context), scope) => Layer.CurrentMemoMap.forkOrCreate(context), (context as any).mapUnsafe.get("effect/Scope"))
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Layer from "effect/Layer"
import * as LayerRef from "effect/LayerRef"
import { makeRefModel } from "./RefModel.ts"

// Two users of one layer, whose build takes a turn.
const Service = Context.Service<number>("Service")
const model = makeRefModel({
  users: 2,
  resources: 3,
  make: (resources) =>
    Effect.map(LayerRef.make(Layer.effect(Service, resources.acquire(Effect.yieldNow))), (ref) => ({
      get: Effect.map(ref.contextEffect, Context.get(Service)),
      invalidate: ref.invalidate,
      isCurrent: (id) => {
        const state = (ref.rcRef as any).state
        return state._tag === "Acquired" && Context.get(state.value as Context.Context<number>, Service) === id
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
