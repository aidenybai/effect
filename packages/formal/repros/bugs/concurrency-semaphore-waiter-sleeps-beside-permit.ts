// Docs of `take`: "Pending `take` calls are scanned in registration order, but
// a request is served only when enough permits are available, so a smaller later
// request may overtake a larger earlier request."
// Here: one permit is free, a request for one permit is pending, and nothing
// serves it. The release wakes only the request for two. Its fiber yields
// before it claims them, `takeIfAvailable` takes one, and the request for two
// goes back to sleep without waking the request that still fits.
// It needs a fiber that yields within a few steps, so this sets the budget.
import * as Effect from "effect/Effect"
import * as Scheduler from "effect/Scheduler"
import * as Semaphore from "effect/Semaphore"

const now = { startImmediately: true }
const stuck = await Effect.runPromise(Effect.gen(function*() {
  const semaphore = yield* Semaphore.make(2)
  yield* semaphore.take(2)
  yield* Effect.forkChild(Effect.provideService(semaphore.take(2), Scheduler.MaxOpsBeforeYield, 3), now)
  const small = yield* Effect.forkChild(semaphore.take(1), now)
  yield* semaphore.release(2)
  yield* Effect.yieldNow
  const stole = yield* semaphore.takeIfAvailable(1)
  yield* Effect.sleep(50)
  const waits = small.pollUnsafe() === undefined
  const free = yield* semaphore.takeIfAvailable(1)
  return stole && waits && free
}))

console.log(stuck ? "a permit is free, and take(1) still waits" : "take(1) got the free permit")
process.exitCode = stuck ? 1 : 0
