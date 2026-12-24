// "If acquisition fails, acquisition errors are surfaced" and a borrower whose
// acquisition failed gets that failure (#10988, #11038). Two borrowers can keep
// each other busy forever instead: each resize that finds nobody asleep bumps
// the failure counter and stops, each borrower that sees a new counter asks for
// another resize before it sleeps. No acquisition is ever attempted again, and
// both fibers and the resizes spin at full CPU.
//
// As in "a failed acquisition settles every waiting borrower" (Pool.test.ts),
// which passes a small `MaxOpsBeforeYield` to its borrowers. Three borrowers
// that start a few yields apart are enough.
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Pool from "effect/Pool"
import * as Scheduler from "effect/Scheduler"

const attempt = (budgets: ReadonlyArray<number>, gap: number) =>
  Effect.scoped(Effect.gen(function*() {
    let attempts = 0
    const pool = yield* Pool.makeWithTTL({
      acquire: Effect.andThen(Effect.yieldNow, Effect.suspend(() => Effect.fail(`failure ${++attempts}`))),
      min: 0,
      max: 1,
      timeToLive: "1 minute"
    })
    const borrowers: Array<Fiber.Fiber<unknown, unknown>> = []
    for (const budget of budgets) {
      borrowers.push(
        yield* Effect.forkChild(
          Effect.flip(Effect.scoped(Pool.get(pool))).pipe(Effect.provideService(Scheduler.MaxOpsBeforeYield, budget)),
          { startImmediately: true }
        )
      )
      for (let i = 0; i < gap; i++) yield* Effect.yieldNow
    }
    yield* Effect.sleep(200)
    return { attempts, waiting: borrowers.filter((fiber) => fiber.pollUnsafe() === undefined).length }
  }))

const found: Array<string> = []
for (const [budgets, gap] of [[[3, 3, 1], 7], [[2, 2, 5], 0], [[5, 5, 5], 6], [[4, 4, 9], 0]] as const) {
  const { attempts, waiting } = await Effect.runPromise(attempt(budgets, gap))
  if (waiting > 0) {
    found.push(`budgets ${budgets}, ${gap} yields apart: ${waiting} waiting after ${attempts} attempts`)
  }
}
console.log(found)
if (found.length > 0) {
  console.log("BUG: borrowers of a failed acquisition spin forever")
  process.exitCode = 1
}
