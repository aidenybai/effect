// `Effect.forkIn` promises that "a fiber that closes its own scope is not interrupted or awaited by
// that close", and #9729 fixed the case where the fiber starts later. With `startImmediately: true` the
// fiber closes the scope before `forkIn` registers it. `forkIn` then finds a closed scope and
// interrupts the fiber that closed it, so the work after the close never runs.
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"

const run = (startImmediately: boolean) =>
  Effect.gen(function*() {
    const scope = yield* Scope.make()
    const fiber = yield* Scope.close(scope, Exit.void).pipe(
      Effect.andThen(Effect.yieldNow),
      Effect.as("closed"),
      Effect.forkIn(scope, { startImmediately })
    )
    return (yield* Fiber.await(fiber))._tag
  })

const later = await Effect.runPromise(run(false))
const immediately = await Effect.runPromise(run(true))
console.log(`started later: ${later}. Started immediately: ${immediately}, expected Success`)
process.exitCode = later === "Success" && immediately === "Success" ? 0 : 1
