// `Pool.get`: "The returned effect waits for an available item when the pool is
// at capacity." `waitForItem` checks for an available
// item before it sleeps, but only when no waiter is registered, and a waiter
// that was woken before stays registered. A woken borrower whose item is gone
// goes back to sleep; when it yields on the way and a new item arrives, the
// wake skips it (it is not asleep yet), and then it sleeps beside the idle item.
//
// As in the tests of Pool, a small `MaxOpsBeforeYield` on the default scheduler
// puts the yield there.
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Pool from "effect/Pool"
import * as Scheduler from "effect/Scheduler"

const attempt = (budget: number, yields: number) =>
  Effect.scoped(Effect.gen(function*() {
    let next = 0
    const pool = yield* Pool.make({ acquire: Effect.andThen(Effect.yieldNow, Effect.sync(() => ++next)), size: 1 })
    const holder = yield* Effect.forkChild(Pool.use(pool, () => Effect.sleep(3)), { startImmediately: true })
    const waiter = yield* Effect.forkChild(
      Pool.use(pool, Effect.succeed).pipe(Effect.provideService(Scheduler.MaxOpsBeforeYield, budget))
    )
    yield* Fiber.join(holder)
    for (let i = 0; i < yields; i++) yield* Effect.yieldNow
    yield* Pool.invalidate(pool, 1)
    yield* Effect.sleep(20)
    return { settled: waiter.pollUnsafe() !== undefined, stats: yield* Pool.stats(pool) }
  }))

const found: Array<string> = []
for (let budget = 1; budget <= 16; budget++) {
  for (let yields = 0; yields <= 12; yields++) {
    const { settled, stats } = await Effect.runPromise(attempt(budget, yields))
    if (!settled) found.push(`budget ${budget}, ${yields} yields: ${stats.idle} idle, ${stats.pending} waiting`)
  }
}
console.log(found)
if (found.length > 0) {
  console.log("BUG: a borrower waits forever beside an idle item")
  process.exitCode = 1
}
