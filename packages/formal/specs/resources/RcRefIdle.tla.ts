// @mutant internal/rcRef.ts :: ? Effect.as(Fiber.interrupt(state.fiber), state) => ? Effect.succeed(state)
import * as Effect from "effect/Effect"
import * as RcRef from "effect/RcRef"
import { makeRefModel } from "./RefModel.ts"

// Two users of one reference, which stays for 10 ms after its last user.
const model = makeRefModel({
  users: 2,
  resources: 3,
  make: (resources) =>
    Effect.map(RcRef.make({ acquire: resources.acquire(), idleTimeToLive: 10 }), (ref) => ({
      get: RcRef.get(ref),
      invalidate: RcRef.invalidate(ref),
      isCurrent: (id) => (ref as any).state._tag === "Acquired" && (ref as any).state.value === id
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

/** @fair */
export const tick = () => {
  model.world.runTimer()
}

export const pass = () => {
  const { world } = model
  if (world.now < 10 && world.timers.every((timer) => timer.at > world.now + 5)) world.now += 5
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  model.world.runTask(index)
}

export const isSound = () => model.isSound()

export const isFresh = () => model.isFresh()

export const isShared = () => model.isShared()

export const isServed = () => model.isServed()

/** An idle resource stays for 10 ms, unless somebody invalidates it. */
export const isKeptWhileIdle = () =>
  invalidated || model.interrupted || model.resources.acquired === 0 || model.resources.open > 0 ||
  model.world.now >= model.returnedAt + 10

/** @eventually */
export const finishes = () => model.isFinished()

/** @eventuallyAlways */
export const releasesEverything = () => model.isFinished() && model.resources.open === 0

/** @refines ./RefCount.tla */
export const refinesRefCount = () => model.view()
