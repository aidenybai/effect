// @mutant Effect.ts :: if (ref.version !== version) { => if (false) {
import * as Chunk from "effect/Chunk"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as HashMap from "effect/HashMap"
import * as HashSet from "effect/HashSet"
import * as Option from "effect/Option"
import * as TxChunk from "effect/TxChunk"
import * as TxHashMap from "effect/TxHashMap"
import * as TxHashSet from "effect/TxHashSet"
import * as TxRef from "effect/TxRef"
import { check } from "../../src/World.ts"
import { EagerWorld } from "./EagerWorld.ts"

const world = new EagerWorld()
const open = world.sync(TxHashMap.make(["order", 0]))
const closed = world.sync(TxHashSet.empty<string>())
const log = world.sync(TxChunk.empty<number>())
const count = world.sync(TxRef.make(0))

/** Moves the order from the map to the set, and logs its value and counts it, in one transaction. */
const move = Effect.tx(Effect.gen(function*() {
  const value = yield* TxHashMap.get(open, "order")
  if (Option.isNone(value)) return yield* Effect.txRetry
  yield* TxHashMap.remove(open, "order")
  yield* TxHashSet.add(closed, "order")
  yield* TxChunk.append(log, value.value)
  yield* TxRef.update(count, (now) => now + 1)
}))

let expected = 0
let adds = 0
let isReopened = false
let isInterrupted = false
let fiber: Fiber.Fiber<void> | undefined = undefined

/** The move yields before every operation of its own and of the engine. @fair */
export const start = () => {
  fiber ??= world.forkEager(move)
}

/** Another fiber changes the order, wherever the move is. A move that has read the old value starts again. */
export const add = () => {
  if (adds === 2) return
  adds++
  const isOpen = HashMap.size(open.ref.value) === 1
  const exit = world.fork(TxHashMap.modify(open, "order", (value) => value + 1)).pollUnsafe()
  check(exit?._tag === "Success" && Option.isSome(exit.value) === isOpen, "answers whether the order is open")
  if (isOpen) expected++
}

/** Another fiber moves the order back once, which the first one doesn't see before its own commit. */
export const reopen = () => {
  if (isReopened || HashSet.size(closed.ref.value) === 0) return
  isReopened = true
  world.fork(Effect.tx(
    Effect.andThen(TxHashSet.remove(closed, "order"), TxHashMap.set(open, "order", expected))
  ))
}

export const interrupt = () => {
  if (fiber === undefined || isInterrupted || fiber.pollUnsafe() !== undefined) return
  isInterrupted = true
  fiber.interruptUnsafe()
}

/** @fair */
export const run = () => {
  world.runTask(0)
}

/** Nobody ever sees the order in both places or in none, nor a log that differs from the count. */
export const isInOnePlace = () => {
  const size = HashMap.size(open.ref.value) + HashSet.size(closed.ref.value)
  check(size === 1, "the order is in one place")
  check(Chunk.size(log.ref.value) === count.value, "the log and the count agree")
}

export const losesNoAddition = () => {
  const value = Option.getOrUndefined(HashMap.get(open.ref.value, "order"))
  check(value === undefined || value === expected, "the map has every addition")
  const last = count.value === 0 ? undefined : Chunk.getUnsafe(log.ref.value, 0)
  check(last === undefined || isReopened || last === expected, "the log has every addition before the move")
}

/** @eventually */
export const ends = () =>
  fiber?.pollUnsafe() !== undefined && (count.value === 1 || (isInterrupted && count.value === 0))
