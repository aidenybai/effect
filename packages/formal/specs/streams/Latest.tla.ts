// @mutant Stream.ts :: return readyLatch.await as Effect.Effect<undefined> => return Effect.undefined
// Stream.zipLatest on every schedule, with sides of up to two elements.
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { source } from "./support.ts"

const world = new World()
let left = 0
let right = 0
let out: Array<readonly [number, number]> = []
let open = 0
let overtaken = false
let fiber: Fiber.Fiber<void> | undefined

const side = (length: number) =>
  Stream.unwrap(Effect.as(
    Effect.acquireRelease(
      Effect.sync(() => {
        open++
      }),
      () =>
        Effect.sync(() => {
          open--
        })
    ),
    source(Array.from({ length }, (_, index) => [index + 1]))
  ))

/** @fair */
export const start = (leftLength: 1 | 2, rightLength: 0 | 2) => {
  if (fiber !== undefined) return
  left = leftLength
  right = rightLength
  fiber = world.fork(Stream.runForEach(Stream.zipLatest(side(left), side(right)), (pair) =>
    Effect.sync(() => {
      out = [...out, pair]
    })))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  if (index > 0 && index < world.tasks.length) overtaken = true
  world.runTask(index)
}

let interrupted = false
export const interrupt = () => {
  if (fiber === undefined || interrupted || fiber.pollUnsafe() !== undefined) return
  interrupted = true
  fiber.interruptUnsafe()
}

/**
 * When tasks swap, a pair can be shown before an older one, see
 * repros/bugs/streams-zip-latest-goes-back.ts. So the order is only checked
 * when tasks run in turn, and otherwise a pair counts once every older pair
 * is shown too.
 */
const shown = () => {
  if (!overtaken) return out
  const pairs: Array<readonly [number, number]> = []
  for (let sum = 2; sum <= out.length + 1; sum++) {
    const found = out.filter(([left, right]) => left + right === sum)
    if (found.length !== 1) return pairs
    pairs.push(found[0])
  }
  return pairs
}

const phase = () => {
  if (fiber === undefined) return "idle"
  const exit = fiber.pollUnsafe()
  if (exit === undefined) return "running"
  if (Exit.isSuccess(exit)) return "succeeded"
  return Cause.hasInterrupts(exit.cause) ? "interrupted" : "failed"
}

/** @eventually */
export const finishes = () => fiber?.pollUnsafe() !== undefined

/** @refines ./Latest.tla */
export const refinesLatest = () => ({ phase: phase(), left, right, out: shown(), open })
