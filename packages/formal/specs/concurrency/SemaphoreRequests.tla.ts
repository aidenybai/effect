// @mutant Semaphore.ts :: if (n < self.waiterPermitsLowerBound) self.waiterPermitsLowerBound = n => self.waiterPermitsLowerBound = n
// @mutant Semaphore.ts :: self.releaseUnsafe(fiber, 0) => void 0
// @mutant Semaphore.ts :: if (this.free < n) return internal.succeed(false) => if (this.free <= n) return internal.succeed(false)
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Semaphore from "effect/Semaphore"
import { World } from "../../src/World.ts"

const world = new World()
const semaphore = Semaphore.makeUnsafe(2) as Semaphore.Semaphore & { readonly permits: number; readonly taken: number }
/** How many permits each request asks for, in the order of arrival. */
let need: Array<number> = []
let waiting: Array<{ readonly id: number; readonly fiber: Fiber.Fiber<void> }> = []
let holding: Array<number> = []
let forgiven = 0
/** One takeIfAvailable, interruption, releaseAll or resize per run. */
let extras = 0
let isWrong = false

const settle = () => {
  waiting = waiting.filter(({ fiber }) => fiber.pollUnsafe() === undefined)
}

const units = () => holding.reduce((sum, id) => sum + need[id - 1], 0)

export const take = (permits: 1 | 2) => {
  if (need.length === 3) return
  need = [...need, permits]
  const id = need.length
  const fiber = world.fork(Effect.map(semaphore.take(permits), (count) => {
    if (count !== permits) isWrong = true
    holding = [...holding, id]
  }))
  waiting = [...waiting, { id, fiber }]
  settle()
}

export const takeIfAvailable = () => {
  if (extras > 0 || need.length === 3) return
  extras++
  const isAvailable = semaphore.permits - semaphore.taken >= 1
  world.fork(Effect.map(semaphore.takeIfAvailable(1), (isTaken) => {
    if (isTaken !== isAvailable) isWrong = true
    if (!isTaken) return
    need = [...need, 1]
    holding = [...holding, need.length]
  }))
}

export const interrupt = (index: 0 | 1) => {
  if (extras > 0 || index >= waiting.length) return
  extras++
  waiting[index].fiber.interruptUnsafe()
  settle()
}

export const release = (index: 0 | 1) => {
  if (index >= holding.length) return
  const id = holding[index]
  holding = holding.filter((other) => other !== id)
  world.fork(semaphore.release(need[id - 1]))
}

export const releaseAll = () => {
  if (extras > 0 || holding.length === 0) return
  extras++
  forgiven = units()
  world.fork(semaphore.releaseAll)
}

export const resize = (permits: 1 | 3) => {
  if (extras > 0) return
  extras++
  world.fork(semaphore.resize(permits))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
  settle()
}

export const answersAreRight = () => !isWrong

const isServed = () => !isOverlooked()

/** @leadsTo isServed */
export const isOverlooked = () => waiting.some(({ id }) => semaphore.taken + need[id - 1] <= semaphore.permits)

/** @refines ./SemaphoreRequests.tla */
export const refinesSemaphore = () => ({
  permits: semaphore.permits,
  taken: semaphore.taken,
  need,
  waiting: new Set(waiting.map(({ id }) => id)),
  holding: new Set(holding),
  forgiven,
  wake: world.tasks.length > 0
})
