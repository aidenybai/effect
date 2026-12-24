// @mutant Effect.ts :: if (mutable.retry || !isTransactionConsistent(mutable)) { => if (mutable.retry) {
// @mutant Effect.ts :: if (!isTransactionConsistent(state)) { => if (false) {
// @mutant Effect.ts :: clear.pending.delete(key) => void key
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as TxRef from "effect/TxRef"
import { check } from "../../src/World.ts"
import { EagerWorld } from "./EagerWorld.ts"

const world = new EagerWorld()
const x = TxRef.makeUnsafe(0)
const y = TxRef.makeUnsafe(0)

const bodies = {
  adds: Effect.tx(Effect.gen(function*() {
    const n = yield* TxRef.get(x)
    yield* Effect.yieldNow
    yield* TxRef.set(x, n + 1)
  })),
  waits: Effect.tx(Effect.flatMap(TxRef.get(x), (n) => n === 0 ? Effect.txRetry : TxRef.set(y, n)))
}

let adder: Fiber.Fiber<void> | undefined = undefined
let other: { readonly body: keyof typeof bodies; readonly fiber: Fiber.Fiber<void> } | undefined = undefined
let interrupted: Fiber.Fiber<void> | undefined = undefined

/** @fair */
export const fork = (body: keyof typeof bodies) => {
  if (other !== undefined) return
  other = { body, fiber: world.forkEager(bodies[body]) }
  adder = world.fork(bodies.adds)
}

export const interrupt = (isAdder: boolean) => {
  const fiber = isAdder ? adder : other?.fiber
  if (interrupted !== undefined || fiber === undefined || fiber.pollUnsafe() !== undefined) return
  interrupted = fiber
  fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1) => {
  if (index < world.tasks.length) world.runTask(index)
}

const isDone = (fiber: Fiber.Fiber<void> | undefined) => fiber?.pollUnsafe() !== undefined
const isSuccess = (fiber: Fiber.Fiber<void> | undefined) => fiber?.pollUnsafe()?._tag === "Success"

/**
 * No addition is lost, and none counts twice. The one that is interrupted can count: its interruption can arrive after
 * its commit (repros/bugs/stm-committed-result-lost.ts).
 */
export const addsOnce = () => {
  if (!isDone(adder) || !isDone(other?.fiber)) return
  const adders = other!.body === "adds" ? [adder, other!.fiber] : [adder]
  const least = adders.filter(isSuccess).length
  const most = least + adders.filter((fiber) => fiber === interrupted && !isSuccess(fiber)).length
  check(x.value >= least && x.value <= most, "counts each addition once")
}

export const copiesACommit = () => {
  check(y.value <= x.value, "copies a value that x had")
  if (isSuccess(other?.fiber) && other?.body === "waits") check(y.value === 1, "wakes up once x is 1")
}

/** A transaction that is over waits for nothing. */
export const leavesNoWaiter = () => {
  if (isDone(other?.fiber)) check(x.pending.size === 0, "removes its waiter")
}

/** Everybody finishes, except one that waits for the write of an interrupted fiber. @eventually */
export const finishes = () =>
  isDone(adder) && (isDone(other?.fiber) || (interrupted === adder && x.value === 0 && x.pending.size === 1))
