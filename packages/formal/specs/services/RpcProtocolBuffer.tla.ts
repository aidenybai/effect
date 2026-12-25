// @heap 10000
// @mutant rpc/Utils.ts :: write = prev => write = f
// @mutant rpc/Utils.ts :: semaphore.withPermits(1) => semaphore.withPermits(0)
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import { withRun } from "effect/rpc/Utils"
import { World } from "../../src/World.ts"

/** The messages of one connection wait until a loop runs, and arrive once and in order. */
const world = new World()
let write: (message: number) => Effect.Effect<void> = () => Effect.void
const protocol = world.sync(
  withRun<{ readonly run: (f: (message: number) => Effect.Effect<void>) => Effect.Effect<never> }>()((send) =>
    Effect.sync(() => {
      write = send
      return {}
    })
  )
)

let sent = 0
const received: Array<number> = []
/** The loop that got the last message. */
let receiver = 0
const loops: Array<Fiber.Fiber<never>> = []
const isStopped = [false, false]
let isLate = false

export const send = () => {
  if (sent >= 3) return
  sent++
  world.sync(write(sent))
}

export const start = () => {
  const id = loops.length
  if (id >= 2) return
  loops.push(world.fork(protocol.run((message) =>
    Effect.sync(() => {
      received.push(message)
      if (isStopped[id]) isLate = true
      receiver = id
    })
  )))
}

export const stop = (id: 0 | 1) => {
  if (loops[id] === undefined || isStopped[id]) return
  isStopped[id] = true
  world.fork(Effect.sync(() => loops[id].interruptUnsafe()))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

export const inOrder = () => received.every((message, index) => message === index + 1)

export const nothingLate = () => !isLate

/** The second loop waits for the first one. */
export const oneAtATime = () => receiver === 0 || isStopped[0]

export const arrives = () => !world.idle || received.length === sent || !loops.some((_, id) => !isStopped[id])
