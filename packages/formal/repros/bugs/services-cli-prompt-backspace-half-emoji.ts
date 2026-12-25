/**
 * `Prompt.String` "echoes input and returns the submitted string". Its cursor counts UTF-16 units, so the backspace key
 * after an emoji removes only half of it, and the prompt returns a lone surrogate, which is no valid Unicode. The left
 * and right keys stop in the middle of an emoji too, and `Prompt.AutoComplete` has the same backspace.
 *
 * Prints what is returned after the keys `a`, `👍`, backspace and enter, which should be `a`.
 */
import * as Prompt from "effect/cli/Prompt"
import * as Effect from "effect/Effect"
import * as FileSystem from "effect/FileSystem"
import * as Layer from "effect/Layer"
import * as Path from "effect/Path"
import * as TestTerminal from "effect/testing/TestTerminal"

const answer = await Effect.runPromise(
  Effect.gen(function*() {
    yield* TestTerminal.inputText("a👍")
    yield* TestTerminal.inputKey("backspace")
    yield* TestTerminal.inputKey("enter")
    return yield* Prompt.run(Prompt.String({ message: "Name" }))
  }).pipe(Effect.provide(Layer.mergeAll(TestTerminal.layer(), FileSystem.layerNoop({}), Path.layer)))
)

console.log(JSON.stringify(answer))
process.exitCode = answer === "a" ? 0 : 1
