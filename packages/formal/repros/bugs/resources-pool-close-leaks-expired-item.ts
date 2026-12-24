// "When the surrounding Scope closes, all pool items are released." The time to
// live fiber removes an expired item from the pool, and only then runs its
// finalizer. The two steps are interruptible, so when the fiber yields between
// them (it does after 2048 operations) and the pool closes, the fiber is
// interrupted and `shutdown` no longer finds the item. It is never released.
//
// Default scheduler and default operation budget: a burst of borrowers leaves
// a few hundred idle items, which expire together, and the pool closes while
// they do. Each pool size moves the point where the fiber yields.
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Fiber from "effect/Fiber"
import * as Pool from "effect/Pool"
import * as Scope from "effect/Scope"

const attempt = (size: number) =>
  Effect.gen(function*() {
    const state = { open: 0 }
    const scope = yield* Scope.make()
    const pool = yield* Pool.makeWithTTL({
      acquire: Effect.acquireRelease(Effect.sync(() => ++state.open), () => Effect.sync(() => --state.open)),
      min: 0,
      max: size,
      timeToLive: 20
    }).pipe(Scope.provide(scope))
    const borrowers = yield* Effect.forEach(
      Array.from({ length: size }),
      () => Effect.forkChild(Pool.use(pool, () => Effect.sleep(1)))
    )
    yield* Fiber.awaitAll(borrowers)
    while (state.open === size) yield* Effect.promise(() => new Promise((resolve) => setImmediate(resolve)))
    yield* Scope.close(scope, Exit.void)
    return state.open
  })

const leaks: Array<string> = []
for (let size = 200; size < 260; size += 3) {
  const open = await Effect.runPromise(attempt(size))
  if (open !== 0) leaks.push(`size ${size}: ${open} left open`)
}
console.log(leaks)
if (leaks.length > 0) {
  console.log("BUG: expired items were never released")
  process.exitCode = 1
}
