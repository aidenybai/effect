// @mutant cluster/internal/resourceRef.ts :: if (from !== undefined && from !== s.value) return undefined => if (false) return undefined
// @mutant cluster/internal/resourceRef.ts :: Fiber.isFiber(releases) ? Fiber.join(releases) : Effect.flatMap(this.release(releases), Fiber.join), => Fiber.isFiber(releases) ? Fiber.join(releases) : Effect.asVoid(this.release(releases)),
// @mutant cluster/internal/resourceRef.ts :: this.state = { _tag: "Failed", ready: Deferred.makeUnsafe(), releasing } => this.state = { _tag: "Failed", ready: pending.ready, releasing }
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
// @ts-expect-error the path leads to another project, which only matters when TypeScript emits
import { ResourceRef } from "../../../effect/src/cluster/internal/resourceRef.ts"
import { World } from "../../src/World.ts"
import { build } from "./build.ts"

// The handlers of an entity. After a defect the entity manager rebuilds them, while requests wait for the new ones.

interface Handlers {
  readonly id: number
}

const world = new World()
const scope = Scope.makeUnsafe()
let built = 0
let live: ReadonlyArray<number> = []
let failures = 0
let willFail = false

const ref = build(
  world,
  ResourceRef.from<Handlers>(scope, (scope) =>
    Effect.gen(function*() {
      const id = ++built
      yield* Scope.addFinalizer(
        scope,
        Effect.andThen(
          Effect.yieldNow,
          Effect.sync(() => {
            live = live.filter((other) => other !== id)
          })
        )
      )
      live = [...live, id]
      yield* Effect.yieldNow
      if (willFail) {
        willFail = false
        return yield* Effect.die("no")
      }
      return { id }
    }))
)

const waiters: Array<Fiber.Fiber<Handlers, never>> = []
const rebuilds: Array<Fiber.Fiber<void>> = []
let handed: ReadonlyArray<boolean> = []
let isClosed = false
// The requests that came after the handlers had failed to start.
let patient: ReadonlyArray<number> = []
const first = ref.getUnsafe()

/** A request takes the handlers, and they have to be running at that moment. */
export const wait = () => {
  if (waiters.length === 2) return
  const last = rebuilds.at(-1)?.pollUnsafe()
  if (last !== undefined && Exit.isFailure(last)) patient = [...patient, waiters.length]
  waiters.push(world.fork(Effect.tap(ref.await, (handlers) =>
    Effect.sync(() => {
      handed = [...handed, ref.getUnsafe() === handlers && live.includes(handlers.id)]
    }))))
}

/** Two defects of the same handlers rebuild them once. */
export const defect = () => {
  if (rebuilds.length > 0) return
  const current = ref.getUnsafe()
  if (current === undefined) return
  const rebuild = ref.rebuildUnsafe({ from: current })
  if (rebuild === undefined) throw new Error("the current handlers can be replaced")
  if (ref.rebuildUnsafe({ from: current }) !== undefined) throw new Error("the same handlers are replaced once")
  rebuilds.push(world.fork(rebuild))
}

/** A defect of handlers that are gone already changes nothing. */
export const lateDefect = () => {
  const current = ref.getUnsafe()
  if (current === undefined || current === first) return
  if (ref.rebuildUnsafe({ from: first }) !== undefined) throw new Error("handlers that are gone aren't replaced")
}

/** The new handlers fail to start. The entity manager tries again. */
export const failNext = () => {
  if (failures === 1) return
  failures++
  willFail = true
}

/** @fair */
export const retry = () => {
  if (rebuilds.length === 0 || rebuilds.length === 3) return
  const exit = rebuilds[rebuilds.length - 1].pollUnsafe()
  if (exit === undefined || Exit.isSuccess(exit)) return
  const rebuild = ref.rebuildUnsafe()
  if (rebuild !== undefined) rebuilds.push(world.fork(rebuild))
}

export const close = () => {
  if (isClosed) return
  isClosed = true
  world.fork(Scope.close(scope, Exit.void))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

/** New handlers start only after the old ones have stopped. */
export const oneGeneration = () => live.length <= 1

/** A request never gets handlers that have stopped. */
export const handsOutLive = () => handed.every((isLive) => isLive)

export const readyIsLive = () => {
  const handlers = ref.getUnsafe()
  return handlers === undefined || live.includes(handlers.id)
}

/** A request ends without handlers only when the ref closed or the new handlers failed to start. */
export const failsForAReason = () =>
  waiters.every((waiter, index) => {
    const exit = waiter.pollUnsafe()
    return exit === undefined || Exit.isSuccess(exit) || isClosed || (failures > 0 && !patient.includes(index))
  })

/**
 * No request waits for ever, and the ref is usable again after every defect.
 *
 * @eventuallyAlways
 */
export const settles = () =>
  world.tasks.length === 0 && waiters.every((waiter) => waiter.pollUnsafe() !== undefined) &&
  (isClosed ? live.length === 0 : ref.getUnsafe() !== undefined)
