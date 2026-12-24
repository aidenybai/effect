// A resource that refreshes twice on a timer and once by hand, where an
// acquisition may fail, while the owner's scope closes at any time.
// @mutant Resource.ts :: Effect.map(self.acquire, Exit.succeed) => Effect.exit(self.acquire)
// @mutant Resource.ts :: Effect.forkScoped( => Effect.forkDetach(
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Resource from "effect/Resource"
import * as Schedule from "effect/Schedule"
import { Generations } from "./Generations.ts"

const generations = new Generations()
let failing = 0
let refresh: Fiber.Fiber<void, string> | undefined = undefined

const resource = generations.make(
  Resource.auto(
    Effect.suspend((): typeof generations.acquire | typeof generations.failingAcquire =>
      generations.next === failing ? generations.failingAcquire : generations.acquire
    ),
    Schedule.upTo(Schedule.spaced(10), { times: 2 })
  )
)

/** The generation, and 0 if the resource doesn't hold one. */
const current = () => {
  const exit = generations.world.syncExit(Resource.get(resource))
  return Exit.isSuccess(exit) ? exit.value : 0
}

/** Lets one acquisition fail. */
export const failNext = () => {
  if (failing === 0) failing = generations.next
}

export const refreshByHand = () => {
  if (refresh === undefined) refresh = generations.world.fork(Resource.refresh(resource))
}

export const close = () => {
  if (generations.isOpen) generations.close()
}

/** @fair */
export const run = (index: 0 | 1) => {
  generations.world.runTask(index)
}

/** @fair */
export const passTime = () => {
  generations.world.runTimer()
}

export const releasesOnce = () => generations.releasesOnce

export const failuresLeaveNothing = () => generations.leftovers <= 1

/** No refresh runs or waits for its time after the owner is closed. */
export const stops = () => !generations.isClosed || generations.world.timers.length === 0

const isDone = () => generations.live.length === 0 && generations.leftovers === 0 && generations.world.idle

/** @leadsTo isDone */
export const isClosed = () => !generations.isOpen && !isDone()

/** @refines ./ScopedRef.tla */
export const refinesScopedRef = () => ({
  isOpen: generations.isOpen,
  current: current(),
  incoming: generations.incoming(current()),
  live: new Set(generations.live),
  released: new Set(generations.released),
  failed: new Set(generations.failed)
})
