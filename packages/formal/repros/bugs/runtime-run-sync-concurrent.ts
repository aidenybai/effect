// `Effect.runSync` promises to run any effect without asynchronous work, and drains the scheduler for
// that: a fiber that spends its budget of 2048 operations yields and goes on. It drains the dispatcher
// of the root fiber only. A child fiber yields to a dispatcher of its own, so the same synchronous
// work that succeeds in sequence dies with an AsyncFiberError once it runs with concurrency.
import * as Effect from "effect/Effect"

const count = (end: number) =>
  Effect.gen(function*() {
    let total = 0
    for (let index = 0; index < end; index++) total += yield* Effect.sync(() => 1)
    return total
  })
const run = (end: number, concurrency: number) => {
  const exit = Effect.runSyncExit(Effect.all([count(end), count(end)], { concurrency }))
  return exit._tag === "Success" ? exit.value.join(", ") : String(exit.cause)
}

console.log(`100 steps, concurrency 2: ${run(100, 2)}`)
console.log(`5000 steps, concurrency 1: ${run(5000, 1)}`)
const actual = run(5000, 2)
console.log(`5000 steps, concurrency 2: ${actual.split("\n")[0].slice(0, 90)}, expected 5000, 5000`)
process.exitCode = actual === "5000, 5000" ? 0 : 1
