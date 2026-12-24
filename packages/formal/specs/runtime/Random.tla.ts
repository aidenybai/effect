// @mutant Random.ts :: const extra = options?.halfOpen === true ? 0 : 1 => const extra = 1
// @mutant Random.ts :: buffer[index] = value => void 0
// @mutant Random.ts :: buffer[Math.min(buffer.length - 1, Math.floor(r.nextDoubleUnsafe() * buffer.length))]! => buffer[Math.floor(r.nextDoubleUnsafe() * buffer.length) + 1]!
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Random from "effect/Random"
import { check } from "../../src/World.ts"

/** Each law runs once: every run takes new fiber ids, so repeated runs would never close the state space. */
let isDone = false

/** The first and the last draw, and some between: tla-ts lists only integers. */
const samples = [0, 0.25, 0.5, 0.75, 0.9999999999999999]
type Draw = 0 | 1 | 2 | 3 | 4

/** A generator that gives `draws` in turns. */
const withDraws = (draws: ReadonlyArray<Draw>) => {
  let index = 0
  return Effect.provideService(Random.Random, {
    nextIntUnsafe: () => 7,
    nextDoubleUnsafe: () => samples[draws[index++ % draws.length]]
  })
}

/** `nextIntBetween` includes the maximum, unless `halfOpen` leaves it out. */
export const staysBetween = (draw: Draw, half: -4 | 0 | 3, width: 1 | 2 | 5, halfOpen: boolean) => {
  if (isDone) return
  isDone = true
  const min = half / 2
  const max = min + width
  const value = Effect.runSync(withDraws([draw])(Random.nextIntBetween(min, max, { halfOpen })))
  check(Number.isInteger(value), "the value is an integer")
  check(value >= min && (halfOpen ? value < max : value <= max), "the value is between the bounds")
  if (draw === 0) check(value === Math.ceil(min), "the first draw gives the minimum")
  if (draw === 4 && !halfOpen) check(value === Math.floor(max), "the last draw gives the maximum")
}

export const nextStaysBelow = (draw: Draw, half: -4 | 0 | 3, width: 1 | 2 | 5) => {
  if (isDone) return
  isDone = true
  const min = half / 2
  const value = Effect.runSync(withDraws([draw])(Random.nextBetween(min, min + width)))
  check(value >= min && value < min + width, "the value is between the bounds")
}

/** `shuffle` returns a permutation, and leaves its input alone. */
export const shufflePermutes = (first: Draw, second: Draw, third: Draw) => {
  if (isDone) return
  isDone = true
  const input = ["a", "b", "c", "d"]
  const output = Effect.runSync(withDraws([first, second, third])(Random.shuffle(input)))
  check([...output].sort().join() === "a,b,c,d", "the output has every element once")
  check(input.join() === "a,b,c,d", "the input is untouched")
}

export const choosesElement = (draw: Draw, length: 0 | 1 | 3) => {
  if (isDone) return
  isDone = true
  const input = ["a", "b", "c"].slice(0, length)
  const exit = Effect.runSyncExit(withDraws([draw])(Random.choice(input)))
  check(Exit.isSuccess(exit) === length > 0, "only an empty input fails")
  if (Exit.isSuccess(exit)) check(input.includes(exit.value), "the choice is an element")
}

export const readsService = (draw: Draw) => {
  if (isDone) return
  isDone = true
  const provide = withDraws([draw])
  check(Effect.runSync(provide(Random.next)) === samples[draw], "next is the draw")
  check(Effect.runSync(provide(Random.nextInt)) === 7, "nextInt is the integer of the service")
  check(Effect.runSync(provide(Random.nextBoolean)) === samples[draw] > 0.5, "nextBoolean halves the draws")
}
