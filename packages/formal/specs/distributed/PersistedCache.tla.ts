// @heap 10000
// @timeout 300
// @mutant persistence/Persistence.ts :: value[1] !== null && value[1] <= clock.currentTimeMillisUnsafe() => value[1] !== null && value[1] < clock.currentTimeMillisUnsafe()
// @mutant persistence/PersistedCache.ts :: Cache.invalidate(inMemory, key)) => Effect.void)
// @mutant persistence/PersistedCache.ts :: if (exit) { => if (exit && exit._tag === "Success") {
import * as Effect from "effect/Effect"
import type * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Persistable from "effect/persistence/Persistable"
import * as PersistedCache from "effect/persistence/PersistedCache"
import * as Persistence from "effect/persistence/Persistence"
import * as Schema from "effect/Schema"
import * as Scope from "effect/Scope"
import { check, World } from "../../src/World.ts"
import { build } from "./build.ts"

// One key, whose lookup succeeds or fails. The store keeps a result for 2 units, the cache in memory for 1.

const world = new World()
class Key extends Persistable.Class<{ payload: { id: string } }>()("Key", {
  primaryKey: (key) => key.id,
  success: Schema.Number,
  error: Schema.String
}) {}
const storeFor = 2
const memoryFor = 1

let lookups = 0
const storedAt: Array<number> = []
let isFailing = false
let isInvalidated = false
let invalidated = false
let wasted = false
let restarted = false
const persistence = build(world, Layer.buildWithScope(Persistence.layerMemory, Scope.makeUnsafe()))
const makeCache = () =>
  build(
    world,
    PersistedCache.make((_: Key) =>
      Effect.gen(function*() {
        yield* Effect.yieldNow
        if (lookups > 0 && !isInvalidated && world.now < storedAt[lookups - 1] + storeFor) wasted = true
        isInvalidated = false
        storedAt.push(world.now)
        lookups++
        return isFailing ? yield* Effect.fail(`no ${lookups}`) : lookups
      }), { storeId: "cache", timeToLive: () => storeFor, inMemoryTTL: () => memoryFor }).pipe(
        Effect.provide(persistence),
        Effect.provideService(Scope.Scope, Scope.makeUnsafe())
      )
  )
let cache = makeCache()
const key = new Key({ id: "k" })

interface Caller {
  readonly fiber: Fiber.Fiber<number, unknown>
  readonly since: number
}
const callers: Array<Caller> = []
let interrupted = -1
const running = () => callers.some((caller) => caller.fiber.pollUnsafe() === undefined)

/** @fair */
export const get = (isFailure: boolean) => {
  if (callers.length === 2) return
  if (!running()) isFailing = isFailure
  callers.push({ fiber: world.fork(cache.get(key)), since: world.now })
}

/** @fair */
export const run = () => {
  world.runTask(0)
}

export const interrupt = (index: 0 | 1) => {
  if (interrupted !== -1 || index >= callers.length || callers[index].fiber.pollUnsafe() !== undefined) return
  interrupted = index
  callers[index].fiber.interruptUnsafe()
}

export const pass = () => {
  if (callers.length === 1 && !running() && world.now < 3) world.now++
}

/** The process restarts, so only the store is left. */
export const restart = () => {
  if (callers.length === 1 && !running() && !restarted && !invalidated) {
    restarted = true
    cache = makeCache()
  }
}

export const invalidate = () => {
  if (callers.length !== 1 || running() || invalidated) return
  invalidated = true
  const before = lookups
  isInvalidated = true
  build(world, cache.invalidate(key))
  build(world, Effect.exit(cache.get(key)))
  check(lookups === before + 1, "the value is looked up again after it was invalidated")
}

const valueOf = (exit: Exit.Exit<number, unknown>) =>
  exit._tag === "Success" ? exit.value : Number(String((exit.cause as any).reasons[0].error).slice(3))

/** Callers share one lookup, and nothing is looked up again while its result lives in the store, a failure too. */
export const noWaste = () => !wasted

const valueFor = (index: number) => {
  const exit = callers[index].fiber.pollUnsafe()
  return exit === undefined || index === interrupted ? undefined : valueOf(exit)
}

/**
 * A result comes from the store while it lives there, or from the memory shortly after another caller got it from
 * the store.
 */
export const isFresh = () =>
  callers.every((caller, index) => {
    const value = valueFor(index)
    if (value === undefined) return true
    if (value < 1 || value > lookups) return false
    const expires = storedAt[value - 1] + storeFor
    return caller.since < expires || callers.some((other, earlier) =>
      earlier < index && valueFor(earlier) === value && other.since < expires && caller.since < other.since + memoryFor
    )
  })

/**
 * Every caller ends.
 *
 * @eventually
 */
export const ends = () => callers.length === 2 && !running()
