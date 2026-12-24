// @mutant internal/effect.ts :: current === fiber ? void_ : fiberInterrupt(fiber) => void_
// @mutant internal/effect.ts :: scopeAddFinalizerUnsafe(scope, fiber, fiberScopeFinalizer(fiber)) => void 0
// @mutant internal/effect.ts :: const fiber = scope.state._tag === "Closed" => const fiber = false
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

const world = new World()
let scope: Scope.Closeable | undefined
let fibers: Array<Fiber.Fiber<void> | undefined> = [undefined, undefined]
let closer = 0
let isClosed = false
let hasOutsideClose = false
let interrupts = 0
let startedLate = false

/** Closes the scope, and remembers who was first. */
const close = (id: number) =>
  Effect.uninterruptible(Effect.suspend(() => {
    const isFirst = scope!.state._tag !== "Closed"
    if (isFirst) closer = id
    return Effect.andThen(
      Scope.close(scope!, Exit.void),
      Effect.sync(() => {
        if (isFirst) isClosed = true
      })
    )
  }))

const started = Effect.sync(() => {
  if (scope!.state._tag === "Closed") startedLate = true
})

const waits = started.pipe(Effect.andThen(Effect.never), Effect.ensuring(Effect.yieldNow))
const closes = Effect.yieldNow.pipe(Effect.andThen(close(2)), Effect.andThen(Effect.yieldNow))

/** @fair */
export const start = (strategy: "sequential" | "parallel") => {
  scope ??= Scope.makeUnsafe(strategy)
}

/**
 * Forks fiber 1 or 2 from a fiber of its own, which ends at once.
 *
 * Fiber 2 closes the scope after its first task only. A fiber that starts immediately and closes the
 * scope before that is interrupted, see `repros/bugs/runtime-fork-in-self-close.ts`.
 */
export const fork = (id: 1 | 2, startImmediately: boolean) => {
  if (scope === undefined || fibers[id - 1] !== undefined) return
  const owner = world.fork(Effect.forkIn(id === 1 ? waits : closes, scope, { startImmediately }))
  const exit = owner.pollUnsafe()
  if (exit?._tag !== "Success") throw new Error("the fork didn't return")
  fibers = fibers.map((fiber, index) => index === id - 1 ? exit.value : fiber)
}

export const closeOutside = () => {
  if (scope === undefined || hasOutsideClose) return
  hasOutsideClose = true
  world.fork(close(0))
}

export const interrupt = (id: 1 | 2) => {
  const fiber = fibers[id - 1]
  if (fiber === undefined || fiber.pollUnsafe() !== undefined || interrupts === 1) return
  interrupts++
  fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** A closed scope starts nothing. */
export const startsNothingLate = () => !startedLate

const hasClosed = () => isClosed

/** @leadsTo hasClosed */
export const isClosing = () => scope?.state._tag === "Closed"

const ids = [1, 2]

/** @refines ./ForkIn.tla */
export const refinesForkIn = () => ({
  scope: scope === undefined || scope.state._tag !== "Closed" ? "open" : hasClosed() ? "closed" : "closing",
  closer,
  state: new Map(ids.map((id) => {
    const fiber = fibers[id - 1]
    return [id, fiber === undefined ? "new" : fiber.pollUnsafe() === undefined ? "running" : "done"]
  })),
  asked: new Set(ids.filter((id) => (fibers[id - 1] as any)?._interruptedCause !== undefined))
})
