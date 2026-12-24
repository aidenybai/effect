// @mutant TxSemaphore.ts :: Effect.ensuring(restore(effect), release) => Effect.tap(restore(effect), release)
// @mutant TxReentrantLock.ts :: Effect.ensuring(restore(effect), release) => Effect.tap(restore(effect), release)
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as HashMap from "effect/HashMap"
import * as Option from "effect/Option"
import * as TxReentrantLock from "effect/TxReentrantLock"
import * as TxSemaphore from "effect/TxSemaphore"
import { check } from "../../src/World.ts"
import { EagerWorld } from "./EagerWorld.ts"

const world = new EagerWorld()
const semaphore = world.sync(TxSemaphore.make(2))
const lock = world.sync(TxReentrantLock.make())
let uses = 0
let isUsing = false
let isOver = false
let isInterrupted = false
let fiber: Fiber.Fiber<void> | undefined = undefined

const use = Effect.ensuring(
  Effect.sync(() => {
    uses++
    isUsing = true
  }),
  Effect.sync(() => {
    isUsing = false
    isOver = true
  })
)
const bodies = {
  withPermits: TxSemaphore.withPermits(semaphore, 2, use),
  withPermitScoped: Effect.scoped(Effect.andThen(TxSemaphore.withPermitScoped(semaphore), use)),
  withReadLock: TxReentrantLock.withReadLock(lock, use),
  withWriteLock: TxReentrantLock.withWriteLock(lock, use),
  bothScopedLocks: Effect.scoped(
    TxReentrantLock.readLock(lock).pipe(Effect.andThen(TxReentrantLock.writeLock(lock)), Effect.andThen(use))
  )
}

const isFree = () =>
  semaphore.permitsRef.value === 2 && HashMap.isEmpty(lock.stateRef.value.readers) &&
  Option.isNone(lock.stateRef.value.writer)

/** @fair */
export const fork = (body: keyof typeof bodies) => {
  if (fiber === undefined) fiber = world.forkEager(bodies[body])
}

/**
 * An interruption from the commit of the acquire to the first operation of the use loses the permit or the lock:
 * repros/bugs/stm-committed-result-lost.ts. This one comes while the acquire can still stop, or once the use has begun.
 */
export const interrupt = () => {
  if (fiber === undefined || isInterrupted || fiber.pollUnsafe() !== undefined) return
  if (uses === 0 && !(isFree() && (fiber as Fiber.Fiber<void> & { readonly interruptible: boolean }).interruptible)) {
    return
  }
  isInterrupted = true
  fiber.interruptUnsafe()
}

/** @fair */
export const run = () => {
  world.runTask(0)
}

export const holdsWhileItUses = () => {
  check(!isUsing || !isFree(), "holds the permits or the lock")
}

/** @eventually */
export const givesBack = () => fiber?.pollUnsafe() !== undefined && isFree() && (isOver || isInterrupted)
