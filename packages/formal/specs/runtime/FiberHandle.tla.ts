// @mutant FiberHandle.ts :: previous?.interruptUnsafe(internalFiberId) => void 0
// @mutant FiberHandle.ts :: Fiber.interruptAllAs(state.fibers, internalFiberId) => Fiber.interruptAllAs(state.fiber ? [state.fiber] : [], internalFiberId)
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as FiberHandle from "effect/FiberHandle"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

const world = new World()
const ids = [1, 2, 3]
const scope = world.sync(Scope.make())
const collection = world.sync(Scope.provide(FiberHandle.make<void, string>(), scope))
let fibers: Array<Fiber.Fiber<void, string> | undefined> = [undefined, undefined, undefined]
let attempts = 0
let failure = 0
let isRemoved = false
let closing: Fiber.Fiber<void> | undefined

const getKey = (_id: number) => 1

const getHeld = (key: number) => {
  const fiber = FiberHandle.getUnsafe(collection)
  return key > 1 || fiber._tag === "None" ? 0 : fibers.indexOf(fiber.value) + 1
}

/** Fibers 1 and 2 fail, and a fiber takes a task to clean up after an interrupt. */
const body = (id: number) =>
  Effect.andThen(Effect.yieldNow, id === 3 ? Effect.void : Effect.fail("failed")).pipe(
    Effect.onInterrupt(() => Effect.yieldNow),
    Effect.onExit((exit) =>
      Effect.sync(() => {
        if (failure === 0 && Exit.isFailure(exit) && !Exit.hasInterrupts(exit)) failure = id
      })
    )
  )

const joined = world.fork(FiberHandle.join(collection))

/** Fibers start in order. A closed collection starts none. */
export const start = (id: 1 | 2 | 3) => {
  if (attempts !== id - 1) return
  attempts = id
  let hasStarted = false
  const exit = world.fork(FiberHandle.run(
    collection,
    Effect.andThen(
      Effect.sync(() => {
        hasStarted = true
      }),
      body(id)
    )
  )).pollUnsafe()
  if (hasStarted && exit?._tag === "Success") {
    fibers = fibers.map((other, index) => index === id - 1 ? exit.value : other)
  }
}

/** Clears the handle. */
export const remove = () => {
  if (isRemoved || closing !== undefined || fibers[1] === undefined) return
  isRemoved = true
  world.fork(FiberHandle.clear(collection))
}

export const close = () => {
  if (closing === undefined) closing = world.fork(Scope.close(scope, Exit.void))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

const getFiber = (id: number) => {
  const fiber = fibers[id - 1]
  if (fiber === undefined) return "new"
  const exit = fiber.pollUnsafe()
  if (exit === undefined) return (fiber as any)._interruptedCause === undefined ? "running" : "asked"
  return Exit.isSuccess(exit) ? "succeeded" : Exit.hasInterrupts(exit) ? "interrupted" : "failed"
}

const isClosed = () => closing?.pollUnsafe() !== undefined

/** @leadsTo isClosed */
export const isClosing = () => closing !== undefined

/** `join` fails with the first failure, and otherwise succeeds once the collection is closed. */
export const joinsFirstFailure = () => {
  const exit = joined.pollUnsafe()
  return exit === undefined ? failure === 0 && !isClosed() : Exit.isFailure(exit) === (failure !== 0)
}

/** @refines ./FiberCollection.tla */
export const refinesFiberCollection = () => ({
  key: new Map(ids.map((id) => [id, getKey(id)])),
  fiber: new Map(ids.map((id) => [id, getFiber(id)])),
  held: new Map(ids.map((key) => [key, getHeld(key)])),
  status: closing === undefined ? "open" : isClosed() ? "closed" : "closing",
  failure
})
