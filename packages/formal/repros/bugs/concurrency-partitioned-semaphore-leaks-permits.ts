// Docs of withPermits: "Once acquired, the permits are released even if the
// wrapped effect fails or is interrupted."
// Here: the scheduler makes the fiber yield right after it acquired the
// permits, which happens at some point in a program that does enough work. When
// the fiber is interrupted there, nobody releases the permits. The handler that
// `take` installs for that has already left the stack, and `withPermits` hasn't
// installed its own yet. Semaphore.withPermits keeps its permits safe.
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as PartitionedSemaphore from "effect/PartitionedSemaphore"

const operationsBeforeYield = 2048

const leaks = await Effect.runPromise(Effect.gen(function*() {
  const leaks: Array<number> = []
  for (let work = 0; work < operationsBeforeYield; work++) {
    const semaphore = yield* PartitionedSemaphore.make<string>({ permits: 2 })
    const fiber = yield* Effect.replicateEffect(Effect.void, work).pipe(
      Effect.andThen(semaphore.withPermits("group", 2)(Effect.never)),
      Effect.forkChild({ startImmediately: true })
    )
    yield* Fiber.interrupt(fiber)
    if ((yield* semaphore.available) !== 2) leaks.push(work)
  }
  return leaks
}))

console.log(`permits were lost in ${leaks.length} of ${operationsBeforeYield} runs, after ${leaks} operations of work`)
process.exitCode = leaks.length > 0 ? 1 : 0
