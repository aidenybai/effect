// @mutant Stream.ts :: const available = sum < 0 ? max : Math.min(sum, max) => const available = sum
// @mutant Stream.ts :: const waitCycles = -remaining / units => const waitCycles = -remaining * 2 / units
// @mutant Stream.ts :: if (weight <= available) { => if (weight < available) {
// Stream.throttle with 2 units in 2 ms, a burst of 1 and both strategies: elements of any cost up to 3
// arrive at any time, and the time of each emission is that of a token bucket.
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Queue from "effect/Queue"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

const units = 2
const burst = 1
const duration = 2

const world = new World()
let strategy: "none" | "enforce" | "shape" = "none"
let dropped: Array<readonly [number, number]> = []
let last = 0
let credit = units * duration
let total = 0
let log: Array<readonly [number, number]> = []
let queue: Queue.Queue<number> | undefined
let fiber: Fiber.Fiber<void> | undefined

const settle = () => {
  while (world.runBatch() || world.runTimer());
}

export const start = (which: "enforce" | "shape") => {
  if (queue !== undefined) return
  strategy = which
  const throttled = (input: Queue.Queue<number>) =>
    Stream.throttle(Stream.fromQueue(input), {
      cost: ([cost]) => cost,
      units,
      burst,
      duration,
      strategy: which
    })
  fiber = world.fork(Effect.gen(function*() {
    queue = yield* Queue.unbounded<number>()
    yield* Stream.runForEach(throttled(queue), (cost) =>
      Effect.sync(() => {
        log = [...log, [world.now, total]]
        total += cost
      }))
  }))
  settle()
}

export const arrive = (delay: 0 | 1 | 3, cost: 1 | 2 | 3) => {
  if (queue === undefined || log.length + dropped.length === 3) return
  world.now += delay
  const at = world.now
  const before = log.length
  Queue.offerUnsafe(queue, cost)
  settle()
  if (log.length === before) {
    dropped = [...dropped, [at, cost]]
    return
  }
  credit = Math.min(credit + units * (at - last), (units + burst) * duration) - cost * duration
  last = at
}

export const keepsRunning = () => fiber === undefined || fiber.pollUnsafe() === undefined

/** @refines ./Throttle.tla */
export const refinesThrottle = () => ({ strategy, last, credit, total, log, dropped })
