// @mutant Stream.ts :: if (Option.isSome(existing)) return offer(existing.value) => if (Option.isSome(existing)) return Effect.forkIn(offer(existing.value), scope)
// Stream.groupBy with a buffer of 1 for each group: it splits the source like Stream.partition does,
// and each group keeps its order whatever the order in which the consumers of the groups run.
// Every task runs in the order of the default scheduler or changes places with the next one.
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { source } from "./support.ts"

const world = new World()
let sides: ReadonlyArray<0 | 1 | 2> = [0, 0, 0, 0]
let pulled = 0
let out: [Array<number>, Array<number>] = [[], []]
let groups: Array<number> = []
let closed = false
let fiber: Fiber.Fiber<void> | undefined

const input = source([[1, 2], [3], [4]], {
  onPull: (index) => {
    pulled = [2, 3, 4][index]
  }
}).pipe(Stream.ensuring(Effect.sync(() => {
  closed = true
})))

const consume = (stream: Stream.Stream<number>, side: 1 | 2) =>
  Stream.runForEach(stream, (value) => {
    out = side === 1 ? [[...out[0], value], out[1]] : [out[0], [...out[1], value]]
    return Effect.yieldNow
  })

/** @fair */
export const start = (first: 1 | 2, second: 1 | 2) => {
  if (fiber !== undefined) return
  sides = [first, second, 2, 1]
  const grouped = Stream.groupBy(input, (value) => Effect.succeed([sides[value - 1] as 1 | 2, value] as const), {
    bufferSize: 1
  })
  fiber = world.fork(Stream.runDrain(Stream.mapEffect(grouped, ([side, stream]) => {
    groups = [...groups, side]
    return consume(stream, side)
  }, { concurrency: "unbounded" })))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

const isDone = () => fiber?.pollUnsafe() !== undefined

/** A key has one group for as long as the source runs. */
export const oneGroupEach = () => new Set(groups).size === groups.length

export const succeeds = () => fiber?.pollUnsafe()?._tag !== "Failure"

/** @eventually */
export const finishes = () => isDone()

/** @refines ./Split.tla */
export const refinesSplit = () => ({ sides, pulled, out, closed, done: isDone() })
