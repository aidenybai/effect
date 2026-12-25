// @mutant internal/effect.ts :: Arr.partition(results, identity) => Arr.partition(results, identity).reverse() as any
// @mutant internal/effect.ts :: if (Arr.isArrayNonEmpty(fails)) { => if (fails.length > 1) {
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Schedule from "effect/Schedule"
import { check, World } from "../../src/World.ts"

/** Each law runs once: every run takes new fiber ids, so repeated runs would never close the state space. */
let isDone = false

type Count = 0 | 1 | 2 | 3

/** Runs an effect whose tasks go in order, and returns its exit. */
const run = <A, E>(effect: Effect.Effect<A, E>): Exit.Exit<A, E> => {
  const world = new World()
  const fiber = world.fork(effect)
  for (let steps = 0; steps < 50 && world.runBatch(); steps++) {}
  const exit = fiber.pollUnsafe()
  if (exit === undefined) throw new Error("The effect didn't end")
  return exit
}

const show = (exit: Exit.Exit<unknown, unknown>) =>
  Exit.isSuccess(exit)
    ? `success ${JSON.stringify(exit.value)}`
    : exit.cause.reasons.map((reason) =>
      reason._tag === "Fail" ? `failure ${JSON.stringify(reason.error)}` : reason._tag
    )
      .join()

const step = (isGood: boolean, id: number): Effect.Effect<number, number> =>
  isGood ? Effect.succeed(id) : Effect.fail(id)

/** `partition` and `validate` run every element, and keep the order of both sides. */
export const partitions = (first: boolean, second: boolean, third: boolean, limit: 1 | 2 | 3) => {
  if (isDone) return
  isDone = true
  const concurrency = limit === 3 ? "unbounded" : limit
  const elements = [first, second, third]
  let calls = 0
  const f = (isGood: boolean, index: number) =>
    Effect.andThen(
      index === 0 ? Effect.yieldNow : Effect.void,
      Effect.suspend(() => {
        calls++
        return step(isGood, index)
      })
    )
  const passes = [0, 1, 2].filter((index) => elements[index])
  const fails = [0, 1, 2].filter((index) => !elements[index])
  check(
    show(run(Effect.partition(elements, f, { concurrency }))) === `success ${JSON.stringify([passes, fails])}`,
    "partition splits"
  )
  check(calls === 3, "partition runs each element once")
  const expected = fails.length > 0 ? `failure ${JSON.stringify(fails)}` : `success ${JSON.stringify(passes)}`
  check(show(run(Effect.validate(elements, f, { concurrency }))) === expected, "validate collects the failures")
}

/** Fails until its attempt `successAt`. */
const attempts = (successAt: number) => {
  const state = { count: 0 }
  const effect = Effect.suspend(() => {
    state.count++
    return step(state.count >= successAt, state.count)
  })
  return { state, effect }
}

/** `times` retries come after the first attempt, and the last error remains. */
export const retries = (times: Count, successAt: 1 | 2 | 3, usesSchedule: boolean) => {
  if (isDone) return
  isDone = true
  const { effect, state } = attempts(successAt)
  const exit = run(usesSchedule ? Effect.retry(effect, Schedule.recurs(times)) : Effect.retry(effect, { times }))
  const isGood = successAt <= times + 1
  check(state.count === Math.min(successAt, times + 1), "retry stops at the success or the limit")
  check(show(exit) === (isGood ? `success ${successAt}` : `failure ${times + 1}`), "retry returns the last exit")
}

/** `times` repetitions come after the first run, and a failure ends them. */
export const repeats = (times: Count, failsAt: 1 | 2 | 3 | 9) => {
  if (isDone) return
  isDone = true
  let count = 0
  const exit = run(Effect.repeat(
    Effect.suspend(() => {
      count++
      return step(count !== failsAt, count)
    }),
    { times }
  ))
  const runs = Math.min(failsAt, times + 1)
  check(count === runs, "repeat stops at the failure or the limit")
  check(show(exit) === (failsAt <= times + 1 ? `failure ${runs}` : `success ${runs}`), "repeat returns the last exit")
}

export const succeedsEventually = (successAt: 1 | 2 | 3) => {
  if (isDone) return
  isDone = true
  const { effect, state } = attempts(successAt)
  check(show(run(Effect.eventually(effect))) === `success ${successAt}`, "eventually gives the first success")
  check(state.count === successAt, "eventually stops there")
}

/** `zip` in sequence skips the right side after a failure, and otherwise pairs left with right. */
export const zips = (left: boolean, right: boolean, concurrent: boolean) => {
  if (isDone) return
  isDone = true
  let hasRight = false
  const other = Effect.suspend(() => {
    hasRight = true
    return step(right, 2)
  })
  const exit = run(Effect.zip(Effect.andThen(Effect.yieldNow, step(left, 1)), other, { concurrent }))
  if (left && right) check(show(exit) === "success [1,2]", "zip pairs the values")
  else if (left || !right && concurrent) check(show(exit) === "failure 2", "the right failure comes first")
  else check(show(exit) === "failure 1", "the left failure remains")
  check(hasRight === (left || concurrent), "the right side runs after a success, or at the same time")
}
