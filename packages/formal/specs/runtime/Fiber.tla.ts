// @mutant internal/effect.ts :: observers[i](exit) => observers[0](exit)
// @mutant internal/effect.ts :: if (fiber._interruptedCause && fiber.interruptible) { => if (false) {
// @mutant internal/effect.ts :: if (this._exit || this._observers === undefined) return => return
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

const world = new World()
let fiber: Fiber.Fiber<void> | undefined
let observers: Array<"new" | "waiting" | "removed" | "called" | "called twice"> = ["new", "new"]
let removeRaw: (() => void) | undefined
let waiter: Fiber.Fiber<void> | undefined
let interrupts = 0

const notify = (index: number) => {
  observers = observers.map((state, other) => index !== other ? state : state === "called" ? "called twice" : "called")
}

/** @fair */
export const start = () => {
  fiber ??= world.fork(
    Effect.yieldNow.pipe(
      Effect.andThen(Effect.uninterruptible(Effect.andThen(Effect.yieldNow, Effect.yieldNow))),
      Effect.andThen(Effect.yieldNow)
    )
  )
}

export const interrupt = () => {
  if (fiber === undefined || fiber.pollUnsafe() !== undefined || interrupts === 2) return
  interrupts++
  fiber.interruptUnsafe()
}

/** Observer 0 is a plain callback. */
export const observe = () => {
  if (fiber === undefined || observers[0] !== "new") return
  if (fiber.pollUnsafe() === undefined) observers = ["waiting", observers[1]]
  removeRaw = fiber.addObserver(() => notify(0))
}

export const forget = () => {
  if (removeRaw === undefined || observers[0] !== "waiting") return
  observers = ["removed", observers[1]]
  removeRaw()
}

/** Observer 1 is a fiber in `Fiber.await`, which stops to observe once it is interrupted. */
export const join = () => {
  if (fiber === undefined || waiter !== undefined) return
  if (fiber.pollUnsafe() === undefined) observers = [observers[0], "waiting"]
  waiter = world.fork(Effect.andThen(Fiber.await(fiber), Effect.sync(() => notify(1))))
}

export const interruptJoin = () => {
  if (waiter === undefined || observers[1] !== "waiting") return
  observers = [observers[0], "removed"]
  waiter.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

const getExit = (): "none" | "success" | "interrupted" => {
  const exit = fiber?.pollUnsafe()
  return exit === undefined ? "none" : exit._tag === "Success" ? "success" : "interrupted"
}

/** @eventually */
export const finishes = () => getExit() !== "none"

/** @refines ./Fiber.tla */
export const refinesFiber = () => ({
  masked: fiber !== undefined && !(fiber as any).interruptible,
  pending: fiber !== undefined && (fiber as any)._interruptedCause !== undefined,
  exit: getExit(),
  observers: new Map(observers.map((state, index) => [index, state]))
})
