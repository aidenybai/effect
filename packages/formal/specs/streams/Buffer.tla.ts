// @mutant Queue.ts :: MutableList.takeNVoid(self.messages, self.messages.length - capacity) => MutableList.takeNVoid(self.messages, self.messages.length - capacity + 1)
// @mutant Queue.ts :: const free = (self.capacity <= 0 ? self.state.takers.size : self.capacity) - self.messages.length => const free = 1 + (self.capacity <= 0 ? self.state.takers.size : self.capacity) - self.messages.length
// Stream.buffer with a capacity of 2 and each strategy, on every schedule.
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { source } from "./support.ts"

const world = new World()
const capacity = 2
let strategy: "none" | "suspend" | "dropping" | "sliding" = "none"
let pulled = 0
/** What the promise of the strategy leaves in the buffer. An offer that waits is its last element. */
let queue: Array<number> = []
let out: Array<number> = []
let closed = false
let interrupted = false
let fiber: Fiber.Fiber<void> | undefined

const input = source([[1], [2], [3], [4]], {
  onPull: (index) => {
    pulled = index + 1
    if (strategy === "suspend" || queue.length < capacity) queue = [...queue, pulled]
    else if (strategy === "sliding") queue = [...queue.slice(1), pulled]
  }
}).pipe(Stream.ensuring(Effect.sync(() => {
  closed = true
})))

/** @fair */
export const start = (which: "suspend" | "dropping" | "sliding") => {
  if (fiber !== undefined) return
  strategy = which
  fiber = world.fork(Stream.runForEachArray(Stream.buffer(input, { capacity, strategy: which }), (chunk) => {
    out = [...out, ...chunk]
    queue = queue.slice(chunk.length)
    return Effect.yieldNow
  }))
}

export const interrupt = () => {
  if (fiber === undefined || interrupted || fiber.pollUnsafe() !== undefined) return
  interrupted = true
  fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

const isDone = () => fiber?.pollUnsafe() !== undefined

export const succeeds = () => interrupted || fiber?.pollUnsafe()?._tag !== "Failure"

/** @eventually */
export const finishes = () => isDone()

/** @refines ./Buffer.tla */
export const refinesBuffer = () => ({ strategy, pulled, queue, out, closed, interrupted, done: isDone() })
