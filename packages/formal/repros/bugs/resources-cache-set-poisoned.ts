// "Sets the value associated with the specified key in the cache", skipping the
// lookup. `Cache.set` stores an entry whose fiber succeeds with the value. When
// that fiber yields before it exits, a concurrent `get` waits for it, and if
// that `get` is interrupted it interrupts the fiber as an abandoned lookup.
// Unlike a lookup, the entry of `set` is not removed then: the key stays in the
// cache with an interrupt as its result, and every later `get` is interrupted.
//
// As in the tests of Pool and RcRef, a small `MaxOpsBeforeYield` on the default
// scheduler puts the yield there.
import * as Cache from "effect/Cache"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Scheduler from "effect/Scheduler"

const attempt = (budget: number, yields: number) =>
  Effect.gen(function*() {
    const cache = yield* Cache.make({ capacity: 10, lookup: (_: string) => Effect.succeed("looked up") })
    yield* Effect.forkChild(
      Cache.set(cache, "key", "set").pipe(Effect.provideService(Scheduler.MaxOpsBeforeYield, budget)),
      { startImmediately: true }
    )
    for (let i = 0; i < yields; i++) yield* Effect.yieldNow
    const reader = yield* Effect.forkChild(Cache.get(cache, "key"), { startImmediately: true })
    yield* Fiber.interrupt(reader)
    yield* Effect.sleep(1)
    return yield* Effect.exit(Cache.get(cache, "key"))
  })

const found: Array<string> = []
for (let budget = 1; budget <= 16; budget++) {
  for (let yields = 0; yields <= 6; yields++) {
    const exit = await Effect.runPromise(attempt(budget, yields))
    if (exit._tag === "Failure") found.push(`budget ${budget}, ${yields} yields`)
  }
}
console.log(found)
if (found.length > 0) {
  console.log("BUG: every later get of the key is interrupted")
  process.exitCode = 1
}
