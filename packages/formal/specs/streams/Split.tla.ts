// @mutant Stream.ts :: if (passFiber) yield* Fiber.join(passFiber) => if (passFiber) yield* Effect.void
// Stream.partition with a capacity of 1: every element goes to one side, whatever the order in which
// the two consumers run.
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Result from "effect/Result"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { source } from "./support.ts"

const world = new World()
let sides: ReadonlyArray<0 | 1 | 2> = [0, 0, 0, 0]
let pulled = 0
let out: [Array<number>, Array<number>] = [[], []]
let closed = false
let fiber: Fiber.Fiber<void> | undefined

const input = source([[1, 2], [3], [4]], {
  onPull: (index) => {
    pulled = [2, 3, 4][index]
  }
}).pipe(Stream.ensuring(Effect.sync(() => {
  closed = true
})))

const consume = (stream: Stream.Stream<number>, index: 0 | 1) =>
  Stream.runForEach(stream, (value) => {
    const next: [Array<number>, Array<number>] = [out[0], out[1]]
    next[index] = [...next[index], value]
    out = next
    return Effect.yieldNow
  })

/** @fair */
export const start = (first: 1 | 2, second: 1 | 2) => {
  if (fiber !== undefined) return
  sides = [first, second, 2, 1]
  fiber = world.fork(Effect.scoped(Effect.gen(function*() {
    const [passes, fails] = yield* Stream.partition(
      input,
      (value) => sides[value - 1] === 1 ? Result.succeed(value) : Result.fail(value),
      { capacity: 1 }
    )
    const one = yield* Effect.forkChild(consume(passes, 0))
    const two = yield* Effect.forkChild(consume(fails, 1))
    yield* Fiber.join(one)
    yield* Fiber.join(two)
  })))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

const isDone = () => fiber?.pollUnsafe() !== undefined

export const succeeds = () => fiber?.pollUnsafe()?._tag !== "Failure"

/** @eventually */
export const finishes = () => isDone()

/** @refines ./Split.tla */
export const refinesSplit = () => ({ sides, pulled, out, closed, done: isDone() })
