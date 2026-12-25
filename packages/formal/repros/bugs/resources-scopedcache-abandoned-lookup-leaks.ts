// ScopedCache.makeWith: "Each lookup runs in its own entry scope, and that scope is
// closed when the entry is invalidated, is evicted by capacity, or when the
// cache's owning scope closes." When the last caller of a pending lookup
// is interrupted, `awaitEntry` removes the entry and then interrupts the lookup.
// When the caller yields between the two and the lookup succeeds, the scope of
// the lookup belongs to no entry any more. Closing the cache does not release it.
//
// As in the tests of Pool and RcRef, a small `MaxOpsBeforeYield` on the default
// scheduler puts the yield there.
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Fiber from "effect/Fiber"
import * as Scheduler from "effect/Scheduler"
import * as Scope from "effect/Scope"
import * as ScopedCache from "effect/ScopedCache"

const attempt = Effect.fnUntraced(function*(budget: number, yields: number) {
  let open = 0
  const scope = yield* Scope.make()
  const cache = yield* ScopedCache.make({
    capacity: 10,
    lookup: (_: string) => Effect.acquireRelease(Effect.sync(() => ++open), () => Effect.sync(() => --open))
  }).pipe(Scope.provide(scope))
  const caller = yield* Effect.forkChild(
    ScopedCache.get(cache, "key").pipe(Effect.provideService(Scheduler.MaxOpsBeforeYield, budget)),
    { startImmediately: true }
  )
  for (let i = 0; i < yields; i++) yield* Effect.yieldNow
  yield* Fiber.interrupt(caller)
  yield* Effect.sleep(5)
  yield* Scope.close(scope, Exit.void)
  return open
})

const found: Array<string> = []
for (let budget = 1; budget <= 32; budget++) {
  for (let yields = 0; yields <= 12; yields++) {
    if (await Effect.runPromise(attempt(budget, yields)) !== 0) found.push(`budget ${budget}, ${yields} yields`)
  }
}
console.log(found)
if (found.length > 0) {
  console.log("BUG: the resource of an abandoned lookup is never released")
  process.exitCode = 1
}
