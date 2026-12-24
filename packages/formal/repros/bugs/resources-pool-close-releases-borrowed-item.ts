// A closing pool waits for the borrowers before it releases their items (test
// "shutdown waits for borrowed items", #8788). `allocate` publishes a new item
// before its own region ends. When the pool closes in between, the resize fiber
// is interrupted and closes the scope of the item, which a borrower may hold.
//
// The fiber has to yield in between. As in the tests of Pool, a small
// `MaxOpsBeforeYield` on the default scheduler puts the yield there.
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Pool from "effect/Pool"
import * as Scheduler from "effect/Scheduler"
import * as Scope from "effect/Scope"

const attempt = (budget: number, yields: number) =>
  Effect.gen(function*() {
    const state = { open: false }
    let usedClosed = false
    const scope = yield* Scope.make()
    const pool = yield* Pool.makeWithTTL({
      acquire: Effect.acquireRelease(
        Effect.sync(() => {
          state.open = true
        }),
        () =>
          Effect.sync(() => {
            state.open = false
          })
      ),
      min: 1,
      max: 1,
      timeToLive: "1 minute",
      timeToLiveStrategy: "creation"
    }).pipe(Scope.provide(scope), Effect.provideService(Scheduler.MaxOpsBeforeYield, budget))
    while (!state.open) yield* Effect.yieldNow
    for (let i = 0; i < yields; i++) yield* Effect.yieldNow
    const borrower = yield* Effect.forkChild(
      Pool.use(pool, () =>
        Effect.andThen(
          Effect.sleep(5),
          Effect.sync(() => {
            if (!state.open) usedClosed = true
          })
        )),
      { startImmediately: true }
    )
    yield* Scope.close(scope, Exit.void)
    yield* Effect.sleep(10)
    borrower.interruptUnsafe()
    return usedClosed
  })

const found: Array<string> = []
for (let budget = 1; budget <= 32; budget++) {
  for (let yields = 0; yields <= 4; yields++) {
    if (await Effect.runPromise(attempt(budget, yields))) found.push(`budget ${budget}, ${yields} yields`)
  }
}
console.log(found)
if (found.length > 0) {
  console.log("BUG: the item was released while a borrower was using it")
  process.exitCode = 1
}
