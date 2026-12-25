// @mutant internal/rcRef.ts :: return Exit.isFailure(exit) ? release(self, acquired) : Effect.void => return Effect.void
import * as Effect from "effect/Effect"
import * as RcRef from "effect/RcRef"
import { PreemptiveWorld } from "./PreemptiveWorld.ts"
import { makeRefModel } from "./RefModel.ts"

// Two users of one reference. One turn ends early, before any of its first twelve operations.
type Operations = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11

const world = new PreemptiveWorld(1)
const model = makeRefModel({
  world,
  users: 2,
  resources: 3,
  make: (resources) =>
    Effect.map(RcRef.make({ acquire: resources.acquire(Effect.yieldNow) }), (ref) => ({
      get: RcRef.get(ref),
      invalidate: RcRef.invalidate(ref),
      isCurrent: (id) => (ref as any).state._tag === "Acquired" && (ref as any).state.value === id
    }))
})
// Fairness needs a `let`: see `repros/gaps/resources-fairness-without-let.tla.ts`.
let interrupted = false

/** @fair */
export const get = () => {
  model.get()
}

/** @fair */
export const finish = (user: 0 | 1) => {
  model.finish(user)
}

export const interrupt = (user: 0 | 1) => {
  if (interrupted) return
  interrupted = true
  model.interrupt(user)
}

export const preemptGet = (operations: Operations) => {
  world.preempt(operations, () => model.get())
}

export const preemptFinish = (user: 0 | 1, operations: Operations) => {
  world.preempt(operations, () => model.finish(user))
}

export const preemptRun = (index: 0 | 1, operations: Operations) => {
  world.preempt(operations, () => world.runTask(index))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

export const isSound = () => model.isSound()

export const isHeldWhileOpen = () => model.isHeldWhileOpen()

export const isFresh = () => model.isFresh()

export const isShared = () => model.isShared()

export const isServed = () => model.isServed()

/** @eventually */
export const finishes = () => model.isFinished()

/** @eventuallyAlways */
export const releasesEverything = () => model.isFinished() && model.resources.open === 0
