// @mutant cluster/internal/resourceMap.ts :: if (--entry.awaiters > 0 || Deferred.isDoneUnsafe(entry.deferred)) { => if (--entry.awaiters > 1 || Deferred.isDoneUnsafe(entry.deferred)) {
// @mutant cluster/internal/resourceMap.ts :: if (existing) { => if (existing && Deferred.isDoneUnsafe(existing.deferred)) {
// @mutant cluster/internal/resourceMap.ts :: return Effect.exit(Effect.andThen(Fiber.interrupt(fiber), Scope.close(scope, exit))) => return Effect.exit(Fiber.interrupt(fiber))
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
// @ts-expect-error the path leads to another project, which only matters when TypeScript emits
import { ResourceMap } from "../../../effect/src/cluster/internal/resourceMap.ts"
import { World } from "../../src/World.ts"
import { build } from "./build.ts"

// The map that holds the running entities of a runner. A resource is an entity: it starts, runs and stops.

const world = new World()
const scope = Scope.makeUnsafe()
let lookups = 0
let live: ReadonlyArray<number> = []
let canFail = false

const map = build(
  world,
  ResourceMap.make((_key: string) =>
    Effect.gen(function*() {
      const id = ++lookups
      yield* Effect.acquireRelease(
        Effect.sync(() => {
          live = [...live, id]
        }),
        () =>
          Effect.sync(() => {
            live = live.filter((other) => other !== id)
          })
      )
      yield* Effect.yieldNow
      return canFail && id === 1 ? yield* Effect.fail("no") : id
    }), { referential: true }).pipe(Effect.provideService(Scope.Scope, scope))
)

const callers: Array<Fiber.Fiber<number, string>> = []
let scenario: "none" | "failure" | "interrupts" | "eviction" = "none"
let interrupted: ReadonlyArray<number> = []
let isRemoved = false
let isClosed = false

/** @fair */
export const choose = (next: "failure" | "interrupts" | "eviction") => {
  if (scenario !== "none") return
  scenario = next
  canFail = next === "failure"
}

/** @fair */
export const get = () => {
  if (scenario === "none" || callers.length === 3) return
  callers.push(world.fork(map.get("entity")))
}

export const interrupt = (index: 0 | 1) => {
  if (scenario !== "interrupts" || index >= callers.length || callers[index].pollUnsafe() !== undefined) return
  if (interrupted.includes(index)) return
  interrupted = [...interrupted, index]
  callers[index].interruptUnsafe()
}

/** The reaper removes only an entity that has started. */
export const evict = () => {
  if (scenario !== "eviction" || isRemoved || map.getUnsafe("entity") === undefined) return
  isRemoved = true
  world.fork(map.remove("entity", () => true))
}

/** @fair */
export const close = () => {
  if (isClosed || callers.length < 3) return
  isClosed = true
  world.fork(Scope.close(scope, Exit.void))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

/** An entity runs at most once at a time on its runner. */
export const oneInstance = () => live.length <= 1

/** What the map hands out is running. */
export const handsOutLive = () => {
  const value = map.getUnsafe("entity")
  return value === undefined || live.includes(value)
}

/** Callers fail only with the error of the lookup, by their own interruption, or because the map is closed. */
export const failsForAReason = () =>
  callers.every((caller, index) => {
    const exit = caller.pollUnsafe()
    if (exit === undefined || Exit.isSuccess(exit)) return true
    return canFail || isClosed || interrupted.includes(index)
  })

/** Without interruption and failure one lookup serves everyone, until the entity is evicted. */
export const sharesTheLookup = () => canFail || interrupted.length > 0 || lookups <= (isRemoved ? 2 : 1)

/**
 * Closing the map stops every entity and answers every caller.
 *
 * @eventually
 */
export const releases = () =>
  isClosed && live.length === 0 && callers.every((caller) => caller.pollUnsafe() !== undefined)
