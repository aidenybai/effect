// @mutant internal/effect.ts :: parentRuntime.children().add(child) => void 0
// @mutant internal/effect.ts :: fiberMiddleware.interruptChildren(this, exit) => undefined
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

const world = new World()
let fibers: Array<Fiber.Fiber<void> | undefined> = [undefined, undefined, undefined]
let isDetached = false
let isStarted = false
let interrupts = 0
const isOver = [false, false, false]

/** The program of a fiber takes a task to clean up, and says when it is over. */
const program = (id: number, body: Effect.Effect<void>): Effect.Effect<void> =>
  body.pipe(
    Effect.ensuring(Effect.yieldNow),
    Effect.ensuring(Effect.sync(() => {
      isOver[id] = true
    }))
  )

const register = (id: number, fiber: Fiber.Fiber<void>) => {
  fibers = fibers.map((other, index) => index === id ? fiber : other)
}

const grandchild = program(2, Effect.andThen(Effect.uninterruptible(Effect.yieldNow), Effect.never))
const child = program(
  1,
  Effect.gen(function*() {
    yield* Effect.yieldNow
    register(2, yield* (isDetached ? Effect.forkDetach(grandchild) : Effect.forkChild(grandchild)))
    return yield* Effect.never
  })
)
const root = program(
  0,
  Effect.gen(function*() {
    yield* Effect.yieldNow
    register(1, yield* Effect.forkChild(child))
    yield* Effect.yieldNow
    yield* Effect.yieldNow
  })
)

/** @fair */
export const start = (detached: boolean) => {
  if (isStarted) return
  isStarted = true
  isDetached = detached
  register(0, world.fork(root))
}

export const interrupt = (id: 0 | 1 | 2) => {
  const fiber = fibers[id]
  if (fiber === undefined || fiber.pollUnsafe() !== undefined || interrupts === 1) return
  interrupts++
  fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

const isDone = (id: number) => fibers[id] === undefined || fibers[id].pollUnsafe() !== undefined

/** The root ends, and leaves nothing behind but what it detached. */
export const endsLast = () => !isStarted || !isDone(0) || (isDone(1) && (isDetached || isDone(2)))

/** @eventually */
export const finishes = () => isStarted && isDone(0)

/** A child keeps the exit of its parent, and an interrupt is the only failure. */
export const keepsExit = () => interrupts > 0 || fibers[0]?.pollUnsafe()?._tag !== "Failure"

const getState = (id: number) =>
  fibers[id] === undefined ? "new" : isDone(id) ? "done" : isOver[id] ? "closing" : "running"

/** The spec numbers the fibers from 1, and 0 stands for no fiber. */
const ids = [1, 2, 3]

/** @refines ./ForkTree.tla */
export const refinesForkTree = () => ({
  state: new Map(ids.map((id) => [id, getState(id - 1)])),
  parent: new Map(
    ids.map((id) => [id, fibers[id - 1] === undefined || (id === 3 && isDetached) ? 0 : id - 1])
  ),
  asked: new Set(ids.filter((id) => (fibers[id - 1] as any)?._interruptedCause !== undefined))
})
