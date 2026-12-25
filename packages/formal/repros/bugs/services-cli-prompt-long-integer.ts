/**
 * `Prompt.Int` has a `max`, "the maximum value that can be entered by the user". The typed digits go through a number
 * and back on every key, so from 22 digits on the text is `1e+21`, which `parseInt` reads as 1 when the user presses
 * enter: the prompt shows a number far over the maximum, accepts it, and returns 1.
 *
 * Prints the answer, which should not be there: the prompt should show an error and wait, so the end of the input
 * fails it.
 */
import * as Prompt from "effect/cli/Prompt"
import * as Effect from "effect/Effect"
import * as FileSystem from "effect/FileSystem"
import * as Layer from "effect/Layer"
import * as Path from "effect/Path"
import * as TestTerminal from "effect/testing/TestTerminal"

const exit = await Effect.runPromiseExit(
  Effect.gen(function*() {
    yield* TestTerminal.inputText(`1${"0".repeat(21)}`)
    yield* TestTerminal.inputKey("enter")
    return yield* Prompt.run(Prompt.Int({ message: "Percent", max: 100 }))
  }).pipe(Effect.provide(Layer.mergeAll(TestTerminal.layer(), FileSystem.layerNoop({}), Path.layer)))
)

console.log(exit._tag, exit._tag === "Success" ? exit.value : "")
process.exitCode = exit._tag === "Success" ? 1 : 0
