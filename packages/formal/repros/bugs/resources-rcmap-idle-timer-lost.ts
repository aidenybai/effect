// "When the reference count reaches zero, the resource will be released after
// this duration" (RcMap.make). The idle fiber of an entry stops when it wakes
// while the entry is in use, and clears `entry.fiber` a few operations later.
// When it yields in between and the last borrower returns, `release` still sees
// the fiber and starts no timer. The idle resource is then never released.
//
// As in the tests of RcRef and Pool, a small `MaxOpsBeforeYield` on the default
// scheduler puts the yield there.
import * as Effect from "effect/Effect"
import * as RcMap from "effect/RcMap"
import * as Scheduler from "effect/Scheduler"

const attempt = (budget: number, yields: number) =>
  Effect.scoped(Effect.gen(function*() {
    let open = 0
    const map = yield* RcMap.make({
      lookup: (_: string) => Effect.acquireRelease(Effect.sync(() => ++open), () => Effect.sync(() => --open)),
      idleTimeToLive: 5
    }).pipe(Effect.provideService(Scheduler.MaxOpsBeforeYield, budget))
    // Starts the idle timer.
    yield* Effect.scoped(RcMap.get(map, "a"))
    // Holds the resource while the timer fires.
    yield* Effect.scoped(Effect.gen(function*() {
      yield* RcMap.get(map, "a")
      const until = Date.now() + 8
      while (Date.now() < until);
      yield* Effect.promise(() => new Promise((resolve) => setTimeout(resolve, 0)))
      for (let i = 0; i < yields; i++) yield* Effect.yieldNow
    }))
    yield* Effect.sleep(500)
    return open
  }))

const found: Array<string> = []
// The timer has to fire within a few operations of the last release, so one round can miss it.
for (let round = 0; round < 20 && found.length === 0; round++) {
  for (let budget = 1; budget <= 16; budget++) {
    const open = await Promise.all(
      Array.from({ length: 5 }, (_, yields) => Effect.runPromise(attempt(budget, yields)))
    )
    open.forEach((count, yields) => {
      if (count !== 0) found.push(`budget ${budget}, ${yields} yields`)
    })
  }
}
console.log(found)
if (found.length > 0) {
  console.log("BUG: the idle resource was never released")
  process.exitCode = 1
}
