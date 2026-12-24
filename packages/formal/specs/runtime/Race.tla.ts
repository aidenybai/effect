// @mutant internal/effect.ts :: if (doneCount >= len) { => if (doneCount >= 1) {
// @mutant internal/effect.ts :: onExit(exit, fiber, i) => onExit(exit, fiber, 0)
// @mutant internal/effect.ts :: options?.onWinner?.({ fiber, index, parentFiber: parent }) => options?.onWinner?.({ fiber, index: 0, parentFiber: parent })
import * as Effect from "effect/Effect"
import type * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

type Outcome = "running" | "success" | "failure" | "interrupted"

const world = new World()
let race: Fiber.Fiber<number, string> | undefined
/** Whether the race is `raceAllFirst`: tla-ts starts it at both values. */
let firstWins!: boolean
let outcomes: Array<Outcome> = ["running", "running", "running"]
let racers: Array<Fiber.Fiber<unknown, unknown> | undefined> = [undefined, undefined, undefined]
let winner = 0
let isCancelled = false

const getOutcome = (exit: Exit.Exit<unknown, unknown> | undefined): Outcome =>
  exit === undefined
    ? "running"
    : exit._tag === "Success"
    ? "success"
    : exit.cause.reasons.every((reason) => reason._tag === "Interrupt")
    ? "interrupted"
    : "failure"

/** Records the fiber of a racer, which takes a task to clean up after an interrupt. */
const racer = (id: number, body: Effect.Effect<unknown>, isFailing: boolean) =>
  Effect.withFiber((fiber) => {
    racers = racers.map((other, index) => index === id - 1 ? fiber : other)
    return Effect.andThen(body, isFailing ? Effect.fail("failed") : Effect.succeed(id))
  }).pipe(
    Effect.onInterrupt(() => Effect.yieldNow),
    Effect.onExit((exit) =>
      Effect.sync(() => {
        outcomes = outcomes.map((outcome, index) => index === id - 1 ? getOutcome(exit) : outcome)
      })
    )
  )

/** @fair */
export const start = (isFailing1: boolean, isFailing2: boolean) => {
  if (race !== undefined) return
  const contenders = [
    racer(1, Effect.yieldNow, isFailing1),
    racer(2, Effect.yieldNow, isFailing2),
    racer(3, Effect.andThen(Effect.uninterruptible(Effect.yieldNow), Effect.yieldNow), false)
  ]
  const options = {
    onWinner: ({ index }: { readonly index: number }) => {
      if (!isCancelled) winner = index + 1
    }
  }
  race = world.fork(firstWins ? Effect.raceAllFirst(contenders, options) : Effect.raceAll(contenders, options))
}

export const cancel = () => {
  if (race === undefined || isCancelled || race.pollUnsafe() !== undefined) return
  isCancelled = true
  race.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** @eventually */
export const finishes = () => race?.pollUnsafe() !== undefined

/** The race returns the value of its winner. */
export const returnsWinner = () => {
  const exit = race?.pollUnsafe()
  return exit?._tag !== "Success" || exit.value === winner
}

const ids = [1, 2, 3]

/** @refines ./Race.tla */
export const refinesRace = () => ({
  firstWins,
  outcome: new Map(outcomes.map((outcome, index) => [index + 1, outcome])),
  winner,
  asked: new Set(ids.filter((id) => (racers[id - 1] as any)?._interruptedCause !== undefined)),
  cancelled: isCancelled,
  result: race?.pollUnsafe() === undefined ? "none" : getOutcome(race.pollUnsafe())
})
