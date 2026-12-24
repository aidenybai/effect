// @mutant Stream.ts :: emitAtMs = clock.currentTimeMillisUnsafe() + durationMs => emitAtMs = Math.min(emitAtMs, clock.currentTimeMillisUnsafe() + durationMs)
// @mutant Stream.ts :: Sink.take(Count.normalizeNonEmpty(chunkSize)), => Sink.take(Count.normalizeNonEmpty(chunkSize) + 1),
// Stream.debounce(3 ms) and Stream.groupedWithin(2, 3 ms) with a consumer that is always ready:
// elements arrive at any time, and a virtual clock shows when each emission happens.
import type * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Queue from "effect/Queue"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

const duration = 3
const world = new World()
let kind: "none" | "debounce" | "groupedWithin" = "none"
let times: ReadonlyArray<number> = []
let log: Array<readonly [number, number, number]> = []
let queue: Queue.Queue<number, Cause.Done> | undefined
let fiber: Fiber.Fiber<void> | undefined

const settle = () => {
  while (world.runBatch());
}

export const start = (which: "debounce" | "groupedWithin") => {
  if (kind !== "none") return
  kind = which
  fiber = world.fork(Effect.gen(function*() {
    queue = yield* Queue.unbounded<number, Cause.Done>()
    const input = Stream.fromQueue(queue)
    const groups = which === "debounce"
      ? Stream.map(Stream.debounce(input, duration), (value) => [value])
      : Stream.groupedWithin(input, 2, duration)
    yield* Stream.runForEach(groups, (group) =>
      Effect.sync(() => {
        log = [...log, [world.now, group[0], group[group.length - 1]]]
      }))
  }))
  settle()
}

const isDone = () => fiber?.pollUnsafe() !== undefined

const canWait = (delay: number) => world.timers.every((timer) => timer.at > world.now + delay)

export const arrive = (delay: 0 | 1 | 2) => {
  if (queue === undefined || isDone() || times.length === 3 || !canWait(delay)) return
  world.now += delay
  times = [...times, world.now]
  Queue.offerUnsafe(queue, times.length)
  settle()
}

export const end = (delay: 0 | 1) => {
  if (queue === undefined || isDone() || !canWait(delay)) return
  world.now += delay
  Queue.endUnsafe(queue)
  settle()
}

export const fire = () => {
  if (world.runTimer()) settle()
}

/** An element that waits has a timer, so it can't stay behind. */
export const neverStuck = () =>
  kind === "none" || world.timers.length > 0 || (log.length === 0 ? 0 : log[log.length - 1][2]) === times.length

export const succeeds = () => fiber?.pollUnsafe()?._tag !== "Failure"

/** @refines ./Timed.tla */
export const refinesTimed = () => ({ kind, times, log, done: isDone() })
