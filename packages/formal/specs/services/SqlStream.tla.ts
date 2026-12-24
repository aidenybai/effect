// @mutant sql/SqlStream.ts :: cbs.onResume() => cbs.onPause()
// @mutant sql/SqlStream.ts :: if (!isFull || (isFull && paused)) { => if (true) {
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import { asyncPauseResume } from "effect/sql/SqlStream"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

const world = new World()

/** A driver that pushes the rows 1 to 4 and stops when the stream asks for a pause. */
const count = 4
let sent = 0
let isPaused = false
let isOver = false
let isClosed = false
let failsAtTheEnd = false
let emit:
  | { readonly single: (row: number) => void; readonly fail: (error: string) => void; readonly end: () => void }
  | undefined

let received: ReadonlyArray<number> = []

const rows = asyncPauseResume<number, string>(
  (callbacks) =>
    Effect.gen(function*() {
      emit = callbacks
      yield* Effect.addFinalizer(() =>
        Effect.sync(() => {
          isClosed = true
        })
      )
      return {
        onPause() {
          isPaused = true
        },
        onResume() {
          isPaused = false
        }
      }
    }),
  1
)

const reader: Fiber.Fiber<void, string> = world.fork(
  Stream.runForEach(rows, (row) =>
    Effect.andThen(
      Effect.yieldNow,
      Effect.sync(() => {
        received = [...received, row]
      })
    ))
)

/** @fair */
export const push = () => {
  if (emit === undefined || isPaused || isOver || isClosed) return
  if (sent < count) emit.single(++sent)
  else {
    isOver = true
    if (failsAtTheEnd) emit.fail("broken")
    else emit.end()
  }
}

export const failAtTheEnd = () => {
  if (!isOver) failsAtTheEnd = true
}

let isInterrupted = false
export const interrupt = () => {
  if (isInterrupted || reader.pollUnsafe() !== undefined) return
  isInterrupted = true
  reader.interruptUnsafe()
}

/** @fair */
export const runTask = (index: 0 | 1) => {
  world.runTask(index)
}

/** No row is lost, sent twice or out of order. */
export const inOrder = () => received.every((row, index) => row === index + 1) && received.length <= sent

/** A row in the hands of the reader, one in the buffer, one that waits for room, and one that is on its way. */
export const isBounded = () => sent - received.length <= 4

export const endsWithAllRows = () => {
  const exit = reader.pollUnsafe()
  if (exit === undefined || isInterrupted) return true
  return received.length === count && (exit._tag === "Failure") === failsAtTheEnd
}

export const closes = () => reader.pollUnsafe() === undefined || !world.idle || isClosed

/** @eventually */
export const ends = () => reader.pollUnsafe() !== undefined
