// @effect-diagnostics apiStabilityLeak:off
import * as Prompt from "effect/cli/Prompt"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as TestTerminal from "effect/testing/TestTerminal"
import { World } from "../../src/World.ts"
import { environment } from "./cliSupport.ts"

/** Presses the keys, and gives the answer, or undefined if the prompt still waits when the input ends. */
export const ask = <A>(prompt: Prompt.Prompt<A>, keys: ReadonlyArray<string>) => {
  const world = new World()
  const fiber = world.fork(
    Effect.gen(function*() {
      for (const key of keys) {
        yield* key.startsWith("^") ? TestTerminal.inputKey(key.slice(1), { ctrl: true }) : TestTerminal.inputKey(key)
      }
      const exit = yield* Effect.exit(Prompt.run(prompt))
      return { exit, output: (yield* TestTerminal.output).join("") }
    }).pipe(Effect.provide(environment))
  )
  while (world.runTask(0) || world.runTimer()) {
    // Runs until nothing is left.
  }
  const result = fiber.pollUnsafe()
  if (result === undefined || Exit.isFailure(result)) throw new Error("the prompt hangs or dies")
  const { exit, output } = result.value
  return { answer: Exit.isSuccess(exit) ? { value: exit.value } : undefined, output }
}
