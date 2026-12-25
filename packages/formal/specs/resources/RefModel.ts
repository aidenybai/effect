import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { make } from "./make.ts"
import { Tracker } from "./Tracker.ts"

/** What RcRef, RcMap, LayerRef and LayerMap have in common for one resource. */
interface Shared<E> {
  readonly get: Effect.Effect<number, E, Scope.Scope>
  readonly invalidate: Effect.Effect<void>
  /** Whether the owner would give this resource to somebody who comes now. */
  readonly isCurrent: (id: number) => boolean
}

/** Users who each get a reference to one shared resource, and keep it until `finish`. */
export const makeRefModel = <E = never>(options: {
  readonly users: number
  readonly resources: number
  readonly world?: World
  readonly make: (resources: Tracker) => Effect.Effect<Shared<E>, never, Scope.Scope>
}) => {
  const world = options.world ?? new World()
  const resources = new Tracker(options.resources, () => world.now)
  const scope = Scope.makeUnsafe()
  const shared = make(world, Scope.provide(options.make(resources), scope))
  const model = {
    world,
    resources,
    fibers: [] as Array<Fiber.Fiber<void, E>>,
    /** How many resources were invalid when each user came. */
    invalidBefore: [] as Array<number>,
    invalid: -1,
    /** When the last user returned its reference. */
    returnedAt: 0,
    finishers: Array.from({ length: options.users }, () => undefined as (() => void) | undefined),
    closer: undefined as Fiber.Fiber<void> | undefined,
    interrupted: false
  }

  const isSettled = () =>
    world.tasks.length === 0 && model.fibers.every((fiber) => fiber.pollUnsafe() !== undefined) &&
    (model.closer === undefined || model.closer.pollUnsafe() !== undefined)

  return Object.assign(model, {
    get() {
      const user = model.fibers.length
      if (user === options.users) return
      model.invalidBefore = [...model.invalidBefore, model.invalid]
      model.fibers.push(world.fork(Effect.scoped(Effect.flatMap(shared.get, (id) =>
        resources.use(
          id,
          user,
          Effect.callback<void>((resume) => {
            model.finishers[user] = () => resume(Effect.void)
          })
        )))))
    },
    finish(user: number) {
      const finisher = model.finishers[user]
      model.finishers[user] = undefined
      if (finisher !== undefined) model.returnedAt = world.now
      finisher?.()
    },
    interrupt(user: number) {
      if (model.interrupted || user >= model.fibers.length || model.fibers[user].pollUnsafe() !== undefined) return
      model.interrupted = true
      model.fibers[user].interruptUnsafe()
    },
    invalidate() {
      model.invalid = resources.acquired
      world.fork(shared.invalidate)
    },
    close() {
      if (model.closer === undefined) model.closer = world.fork(Scope.close(scope, Exit.void))
    },

    isSettled,
    isFinished: () => model.fibers.length === options.users && isSettled(),

    isSound() {
      if (!resources.releasedOnce) return false
      // Nothing stays open that nobody holds and nobody can get.
      return world.tasks.length > 0 ||
        resources.phase.every((phase, id) => phase !== "open" || resources.users[id].length > 0 || shared.isCurrent(id))
    },

    /** Nobody holds a released resource. */
    isHeldWhileOpen: () => resources.users.every((users, id) => users.length === 0 || resources.phase[id] === "open"),

    /** Who comes after an invalidation never gets a resource from before it. */
    isFresh: () => resources.users.every((users, id) => users.every((user) => id >= model.invalidBefore[user])),

    /** Two resources are only in use at once when the older one was invalidated. */
    isShared: () => {
      const held = resources.users.flatMap((users, id) => users.length > 0 ? [id] : [])
      return held.length < 2 || model.invalid >= held[held.length - 2]
    },

    /** Nobody is interrupted while no one closes the owner or interrupts a user. */
    isServed: () =>
      model.closer !== undefined || model.interrupted ||
      model.fibers.every((fiber) => {
        const exit = fiber.pollUnsafe()
        return exit === undefined || exit._tag === "Success"
      }),

    /** The variables of `RefCount.tla`. */
    view: () => ({
      phase: { ...resources.phase.map((phase) => phase === "open" ? "live" : phase) },
      holds: { ...resources.users.map((users) => new Set(users)) },
      stale: new Set(resources.phase.flatMap((phase, id) => phase !== "new" && !shared.isCurrent(id) ? [id] : [])),
      closed: model.closer !== undefined
    })
  })
}
