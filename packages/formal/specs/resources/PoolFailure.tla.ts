// @mutant Pool.ts :: Effect.forkIn(Effect.andThen(item.finalizer, onAcquire), self.state.scope, { startImmediately: true }) => onAcquire
import * as Effect from "effect/Effect"
import * as Pool from "effect/Pool"
import { makePoolModel } from "./PoolModel.ts"

// The first two of the acquisitions fail, after they opened something. Nothing invalidates an item here,
// because that can make a borrower wait forever: `repros/bugs/resources-pool-borrower-hangs-beside-failed-item.ts`.
// Nothing closes the pool: `repros/bugs/resources-pool-close-leaks-failed-acquisition.ts`.
const failures = 2
const model = makePoolModel<number>({
  borrowers: 3,
  items: 5,
  starts: true,
  make: (items) =>
    Pool.make({
      acquire: Effect.suspend(() =>
        items.acquired < failures ? items.acquireAndFail(Effect.yieldNow) : items.acquire(Effect.yieldNow)
      ),
      size: 1
    })
})
let interrupted = false

/** @fair */
export const borrow = () => {
  model.borrow()
}

export const interrupt = (user: 0 | 1 | 2) => {
  interrupted = true
  model.interrupt(user)
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  model.world.runTask(index)
}

export const isSound = () => model.isSound()

const failed = () =>
  model.fibers.flatMap((fiber) => {
    const exit = fiber.pollUnsafe()
    if (exit === undefined || exit._tag === "Success") return []
    return exit.cause.reasons.flatMap((reason) => reason._tag === "Fail" ? [reason.error] : [])
  })

/** One failed acquisition fails at most one borrower. */
export const failsOneBorrowerEach = () => {
  const errors = failed()
  return errors.every((error, index) => error < failures && errors.indexOf(error) === index)
}

/** A borrower fails with a failed acquisition, or because it is interrupted. */
export const servesTheOthers = () =>
  interrupted ||
  model.fibers.every((fiber) => {
    const exit = fiber.pollUnsafe()
    return exit === undefined || exit._tag === "Success" || exit.cause.reasons.every((reason) => reason._tag === "Fail")
  })

export const releasesFailedAcquisitions = () =>
  !model.isSettled() ||
  model.items.phase.slice(0, Math.min(failures, model.items.acquired)).every((phase) => phase === "released")

/** @eventually */
export const finishes = () => model.isFinished()
