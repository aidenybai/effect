import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Pool from "effect/Pool"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { make } from "./make.ts"
import { Tracker } from "./Tracker.ts"

/** Borrowers of one real pool, who each use an item for one turn. */
export const makePoolModel = <E = never>(options: {
  readonly borrowers: number
  readonly items: number
  /** A borrower keeps its item until `finish`, and not for one turn. */
  readonly holds?: boolean
  /** The model starts before the pool has acquired its minimum size. */
  readonly starts?: boolean
  readonly make: (items: Tracker) => Effect.Effect<Pool.Pool<number, E>, never, Scope.Scope>
}) => {
  const world = new World()
  const items = new Tracker(options.items, () => world.now)
  const scope = Scope.makeUnsafe()
  const pool = make(world, Scope.provide(options.make(items), scope))
  while (!options.starts && world.tasks.length > 0) world.runTask(0)
  const model = {
    world,
    items,
    pool,
    fibers: [] as Array<Fiber.Fiber<void, E>>,
    closer: undefined as Fiber.Fiber<void> | undefined,
    interrupted: false,
    invalidated: false,
    /** When the last borrower returned its item. */
    returnedAt: 0,
    finishers: Array.from({ length: options.borrowers }, () => undefined as (() => void) | undefined)
  }

  const body = (user: number) =>
    options.holds
      ? Effect.callback<void>((resume) => {
        model.finishers[user] = () => resume(Effect.void)
      })
      : Effect.yieldNow

  const isHealthy = (id: number): boolean => {
    for (const item of pool.state.items) {
      if (item.exit._tag === "Success" && item.exit.value === id) return !pool.state.invalidated.has(item)
    }
    return false
  }

  /** No task is left, and every borrower and the closer are done. */
  const isSettled = () =>
    world.tasks.length === 0 && model.fibers.every((fiber) => fiber.pollUnsafe() !== undefined) &&
    (model.closer === undefined || model.closer.pollUnsafe() !== undefined)

  return Object.assign(model, {
    borrow() {
      const user = model.fibers.length
      if (user === options.borrowers) return
      model.fibers.push(world.fork(Pool.use(pool, (id) => items.use(id, user, body(user)))))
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
    invalidate(id: number) {
      if (model.invalidated || id >= items.acquired) return
      model.invalidated = true
      world.fork(Pool.invalidate(pool, id))
    },
    close() {
      if (model.closer === undefined) model.closer = world.fork(Scope.close(scope, Exit.void))
    },

    isSettled,
    isFinished: () => model.fibers.length === options.borrowers && isSettled(),

    /** What holds in every state, whatever the options are. */
    isSound() {
      if (!items.releasedOnce) return false
      if (isSettled() && (pool.state.usage !== 0 || pool.state.waiters.size !== 0)) return false
      return model.closer?.pollUnsafe() === undefined || items.open === 0
    },

    /** Nobody is interrupted or fails while no one closes the pool or interrupts a borrower. */
    isServed: () =>
      model.closer !== undefined || model.interrupted ||
      model.fibers.every((fiber) => {
        const exit = fiber.pollUnsafe()
        return exit === undefined || exit._tag === "Success"
      }),

    /** The variables of `Pool.tla`. */
    view: () => ({
      phase: { ...items.phase },
      users: { ...items.users.map((users) => new Set(users)) },
      broken: new Set(items.phase.flatMap((phase, id) => phase !== "new" && !isHealthy(id) ? [id] : [])),
      closed: pool.state.isShuttingDown
    })
  })
}
