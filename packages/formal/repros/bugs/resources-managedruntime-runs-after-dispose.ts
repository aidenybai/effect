// "A runtime cannot be reused after disposal" (ManagedRuntime.make), and new work
// dies with "ManagedRuntime disposed".
// `disposeEffect` clears `cachedContext` and then closes the scope that
// interrupts the layer build. When its fiber yields in between and the build
// completes, the build sets `cachedContext` again. From then on `runFork`,
// `runSync` and `runPromise` run on the services that disposal has released.
//
// Default scheduler and default operation budget: the disposing fiber does some
// work first, so that its 2048th operation falls between the two steps.
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as ManagedRuntime from "effect/ManagedRuntime"

class Connection extends Context.Service<Connection, { open: boolean }>()("Connection") {}

const attempt = async (work: number, maps: number) => {
  const runtime = ManagedRuntime.make(Layer.effect(
    Connection,
    Effect.acquireRelease(
      Effect.andThen(Effect.yieldNow, Effect.sync(() => ({ open: true }))),
      (connection) =>
        Effect.sync(() => {
          connection.open = false
        })
    )
  ))
  const build = Effect.runFork(Effect.exit(runtime.contextEffect))
  await Effect.runPromise(Effect.gen(function*() {
    for (let i = 0; i < work; i++) yield* Effect.sync(() => i)
    for (let i = 0; i < maps; i++) yield* Effect.map(Effect.void, () => i)
    yield* runtime.disposeEffect
  }))
  await Effect.runPromise(Fiber.await(build))
  return Effect.runSync(Effect.exit(Effect.sync(() => runtime.runSync(Connection))))
}

const found: Array<string> = []
for (let work = 1980; work < 2060; work++) {
  for (const maps of [0, 1, 2]) {
    const exit = await attempt(work, maps)
    if (exit._tag === "Success") found.push(`${work} + ${maps}: got a connection with open = ${exit.value.open}`)
  }
}
console.log(found)
if (found.length > 0) {
  console.log("BUG: a disposed runtime runs effects on released services")
  process.exitCode = 1
}
