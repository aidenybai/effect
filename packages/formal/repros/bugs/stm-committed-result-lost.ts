// The docs of `TxSemaphore.withPermit` promise that the permit is "released afterwards, even if the effect fails or is
// interrupted", and those of `TxReentrantLock.withWriteLock` that the lock is "automatically released after the effect
// completes, fails, or is interrupted". Their code says that "the handoff from a successful acquisition to the release
// finalizer stays protected".
// Here: a fiber that has used up its budget of operations yields between the commit of a transaction and the use of its
// result. An interruption that arrives then discards the result, so nobody releases the permit or the lock again.
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as TxReentrantLock from "effect/TxReentrantLock"
import * as TxSemaphore from "effect/TxSemaphore"

/** Counts the interruptions of `make().use` after which `isLost` holds. */
const countLost = Effect.fnUntraced(function*(
  make: Effect.Effect<{
    readonly use: Effect.Effect<unknown>
    readonly isLost: Effect.Effect<boolean>
  }>
) {
  let lost = 0
  // The default budget is 2048 operations, so some of these fibers yield inside `use`.
  for (let operations = 1980; operations < 2048; operations++) {
    const { isLost, use } = yield* make
    const fiber = yield* Effect.forkChild(Effect.gen(function*() {
      for (let i = 0; i < operations; i++) yield* Effect.sync(() => {})
      yield* use
    }))
    yield* Effect.yieldNow
    yield* Fiber.interrupt(fiber)
    if (yield* isLost) lost++
  }
  return lost
})

const lost = await Effect.runPromise(Effect.all({
  permits: countLost(Effect.gen(function*() {
    const semaphore = yield* TxSemaphore.make(1)
    return {
      use: TxSemaphore.withPermit(semaphore, Effect.void),
      isLost: Effect.map(TxSemaphore.available(semaphore), (permits) => permits === 0)
    }
  })),
  locks: countLost(Effect.gen(function*() {
    const lock = yield* TxReentrantLock.make()
    return {
      use: TxReentrantLock.withWriteLock(lock, Effect.void),
      isLost: TxReentrantLock.writeLocked(lock)
    }
  }))
}))
console.log("lost in 68 interruptions:", lost)
process.exitCode = lost.permits + lost.locks === 0 ? 0 : 1
