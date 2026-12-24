// `Pool.get`: "The returned effect waits for an available item when the pool is
// at capacity. If acquiring a new item fails, the effect fails with the
// acquisition error." Here a borrower gets neither and waits forever, on the
// default scheduler and without any interruption:
//
// 1. The first borrower invalidates its broken connection. The replacement
//    fails, and the pool keeps that failure as an item for the next borrower.
// 2. The second borrower asks the pool to grow (2 borrowers, max 2) and sleeps.
//    It does not take the kept failure, because the pool can still grow.
// 3. The first borrower finishes before the resize runs. The target is 1 again
//    and the failed item counts as active, so the resize returns without
//    acquiring and without waking the second borrower.
//
// The pool now holds one failed item, one waiter and no fiber that would ever
// wake it. Only another borrower can.
import * as Deferred from "effect/Deferred"
import * as Effect from "effect/Effect"
import * as Pool from "effect/Pool"

let attempts = 0

const program = Effect.scoped(Effect.gen(function*() {
  const pool = yield* Pool.makeWithTTL({
    acquire: Effect.suspend(() => ++attempts === 1 ? Effect.succeed("connection") : Effect.fail("refused")),
    min: 1,
    max: 2,
    timeToLive: "1 minute"
  })
  const done = yield* Deferred.make<void>()
  yield* Effect.forkChild(
    Pool.use(pool, (connection) => Effect.andThen(Pool.invalidate(pool, connection), Deferred.await(done))),
    { startImmediately: true }
  )
  const second = yield* Effect.forkChild(Effect.exit(Pool.use(pool, Effect.succeed)), { startImmediately: true })
  yield* Deferred.succeed(done, undefined)
  yield* Effect.sleep(300)
  return { settled: second.pollUnsafe() !== undefined, attempts, stats: yield* Pool.stats(pool) }
}))

const result = await Effect.runPromise(program)
console.log(result)
if (!result.settled) {
  console.log("BUG: the second borrower waits forever")
  process.exitCode = 1
}
