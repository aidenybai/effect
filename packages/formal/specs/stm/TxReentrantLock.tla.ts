// @mutant TxReentrantLock.ts :: if (readerId !== fiberId && Option => if (readerId === fiberId && Option
// @mutant TxReentrantLock.ts :: const newWriter = newCount <= 0 => const newWriter = newCount <= 1
// @mutant TxReentrantLock.ts :: const newReaders = newCount === 0 => const newReaders = newCount >= 0
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as HashMap from "effect/HashMap"
import * as Option from "effect/Option"
import * as TxReentrantLock from "effect/TxReentrantLock"
import { World } from "../../src/World.ts"

type Id = 0 | 1

const ids = [0, 1] as const
const world = new World()
const lock = world.sync(TxReentrantLock.make())

const yieldNow = Effect.yieldNow
const read = <A>(effect: Effect.Effect<A>) => TxReentrantLock.withReadLock(lock, effect)
const write = <A>(effect: Effect.Effect<A>) => TxReentrantLock.withWriteLock(lock, effect)

/** Each body yields before it takes or gives back a lock, so that one step changes the lock once. */
const bodies = {
  reads: read(yieldNow),
  readsTwice: read(Effect.andThen(yieldNow, Effect.andThen(read(yieldNow), yieldNow))),
  upgrades: read(Effect.andThen(yieldNow, Effect.andThen(write(yieldNow), yieldNow))),
  writes: write(yieldNow),
  readsWhileItWrites: write(Effect.andThen(yieldNow, Effect.andThen(read(yieldNow), yieldNow))),
  writesTwice: write(Effect.andThen(yieldNow, Effect.andThen(write(yieldNow), yieldNow)))
}
type Body = keyof typeof bodies

const started: Array<{ readonly body: Body; readonly fiber: Fiber.Fiber<void> } | undefined> = [undefined, undefined]

/** The fibers choose from the same bodies, so the second starts second. @fair */
export const fork = (id: Id, body: Body) => {
  if (id === 1 && started[0] === undefined) return
  if (started[id] === undefined) started[id] = { body, fiber: world.fork(bodies[body]) }
}

/** @fair */
export const run = (index: 0 | 1) => {
  if (index < world.tasks.length) world.runTask(index)
}

const getIndex = (fiberId: number) => started.findIndex((other) => other?.fiber.id === fiberId)
const getReads = (id: Id) => {
  const fiber = started[id]?.fiber
  return fiber === undefined ? 0 : Option.getOrElse(HashMap.get(lock.stateRef.value.readers, fiber.id), () => 0)
}

/** @refines ./TxReentrantLock.tla */
export const refinesTxReentrantLock = () => {
  const { writer } = lock.stateRef.value
  return {
    reads: { 0: getReads(0), 1: getReads(1) },
    writer: Option.isSome(writer) ? getIndex(writer.value[0]) : 2,
    writes: Option.isSome(writer) ? writer.value[1] : 0
  }
}

const isDone = (id: Id) => started[id]?.fiber.pollUnsafe() !== undefined

/** Two readers that both upgrade wait for each other, as with every lock of this kind. @eventually */
export const finishes = () =>
  ids.every(isDone)
    ? HashMap.isEmpty(lock.stateRef.value.readers) && Option.isNone(lock.stateRef.value.writer)
    : ids.every((id) => started[id]?.body === "upgrades" && getReads(id) === 1)
