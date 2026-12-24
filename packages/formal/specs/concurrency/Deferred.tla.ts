// Fibers that wait for a deferred while others complete it with a value, a
// failure, an effect that takes a while, or the interruption of that effect.
// @mutant Deferred.ts :: if (self.effect) return false => if (false) return false
// @mutant Deferred.ts :: self.resumes.push(resume) => self.resumes = [resume]
// @mutant Deferred.ts :: if (index >= 0) resumes.splice(index, 1) => resumes.length = 0
// @mutant Deferred.ts :: internalEffect.exit(restore(self)), => internalEffect.exit(self),
import * as Cause from "effect/Cause"
import * as Deferred from "effect/Deferred"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

const world = new World()
const deferred = Deferred.makeUnsafe<number, number>()
let waiting: Array<{ readonly id: number; readonly fiber: Fiber.Fiber<number, number> }> = []
/** What each fiber saw, and 0 while it waits or after it was interrupted. */
let got: Array<readonly [number, number]> = []
let arrived = 0
let wins = 0
let losses = 0
let interrupts = 0
let completions = 0
let slow: Fiber.Fiber<unknown> | undefined = undefined

/** 1 is a success, 2 a failure and 3 an interruption. */
const codeOf = (exit: Exit.Exit<number, number>): number =>
  Exit.isSuccess(exit) ? exit.value : Cause.hasInterruptsOnly(exit.cause) ? 3 : 2

const settle = () => {
  got = got.concat(waiting.flatMap(({ fiber, id }) => {
    const exit = fiber.pollUnsafe()
    return exit === undefined ? [] : [[id, codeOf(exit)] as const]
  }))
  waiting = waiting.filter(({ fiber }) => fiber.pollUnsafe() === undefined)
}

const complete = (effect: Effect.Effect<boolean>) => {
  completions++
  const fiber = world.fork(Effect.map(effect, (isWinner) => {
    if (isWinner) wins++
    else losses++
  }))
  settle()
  return fiber
}

export const wait = () => {
  if (arrived === 3) return
  arrived++
  waiting = [...waiting, { id: arrived, fiber: world.fork(Deferred.await(deferred)) }]
  settle()
}

export const succeed = () => {
  if (completions < 2) complete(Deferred.succeed(deferred, 1))
}

export const fail = () => {
  if (completions < 2) complete(Deferred.fail(deferred, 2))
}

export const completeSlowly = () => {
  if (completions < 2 && slow === undefined) {
    slow = complete(Deferred.complete(deferred, Effect.as(Effect.yieldNow, 1)))
  }
}

export const interruptSlow = () => {
  if (slow === undefined || slow.pollUnsafe() !== undefined || interrupts > 0) return
  interrupts++
  const isFirst = !Deferred.isDoneUnsafe(deferred)
  slow.interruptUnsafe()
  // The interrupted fiber completes the deferred, but can't say so itself.
  if (isFirst && Deferred.isDoneUnsafe(deferred)) wins++
  settle()
}

export const interrupt = (index: 0 | 1) => {
  if (interrupts > 0 || index >= waiting.length) return
  interrupts++
  const { fiber } = waiting[index]
  waiting = waiting.filter((other) => other.fiber !== fiber)
  fiber.interruptUnsafe()
  settle()
}

/** @fair */
export const run = () => {
  world.runTask(0)
  settle()
}

export const onlyInterruptedCompletionsDontAnswer = () =>
  wins + losses + interrupts >= completions || world.tasks.length > 0

const isServed = () => waiting.length === 0

/** @leadsTo isServed */
export const waitsForSlow = () => !isServed() && slow !== undefined

/** @refines ./Deferred.tla */
export const refinesDeferred = () => ({
  result: deferred.effect === undefined ? 0 : codeOf(deferred.effect as Exit.Exit<number, number>),
  waiting: new Set(waiting.map(({ id }) => id)),
  got: new Map(got),
  wins
})
