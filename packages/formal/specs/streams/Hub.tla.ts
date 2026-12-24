// @mutant Stream.ts :: : PubSub.bounded<A>(options), => : PubSub.dropping<A>(options),
// Stream.broadcastN with two consumers and a capacity of 1. The second consumer may stop early.
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { source } from "./support.ts"

const world = new World()
let pulled = 0
let out: [Array<number>, Array<number>] = [[], []]
let quota = [0, 0]
let ended = [false, false]
let closed = false
let fiber: Fiber.Fiber<void> | undefined

const input = source([[1], [2], [3]], {
  onPull: (index) => {
    pulled = index + 1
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
  }).pipe(Effect.ensuring(Effect.sync(() => {
    ended = ended.map((other, position) => other || position === index)
  })))

/** @fair */
export const start = (second: 1 | 3) => {
  if (fiber !== undefined) return
  quota = [3, second]
  fiber = world.fork(Effect.scoped(Effect.gen(function*() {
    const [left, right] = yield* Stream.broadcastN(input, { n: 2, capacity: 1 })
    const one = yield* Effect.forkChild(consume(left, 0))
    const two = yield* Effect.forkChild(consume(second === 1 ? Stream.take(right, 1) : right, 1))
    yield* Fiber.join(one)
    yield* Fiber.join(two)
  })))
}

/** @fair */
export const run = (index: 0 | 1 | 2 | 3) => {
  world.runTask(index)
}

const isDone = () => fiber?.pollUnsafe() !== undefined

export const succeeds = () => fiber?.pollUnsafe()?._tag !== "Failure"

/** @eventually */
export const finishes = () => isDone()

/** @refines ./Hub.tla */
export const refinesHub = () => ({ quota, pulled, out, ended, closed })
