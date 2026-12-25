/**
 * `Prompt.Toggle` switches on the space key, but looks for a key named `" "`. Node's `readline`, which the terminal of
 * `@effect/platform-node` reads keys with, names it `"space"`, as `Prompt.MultiSelect` expects. So on a real terminal
 * the space key only beeps.
 *
 * Prints the name that node gives to the key and the answer after that key and enter, which should be `true`.
 */
import * as Prompt from "effect/cli/Prompt"
import * as Effect from "effect/Effect"
import * as FileSystem from "effect/FileSystem"
import * as Layer from "effect/Layer"
import * as Path from "effect/Path"
import * as TestTerminal from "effect/testing/TestTerminal"
import * as Readline from "node:readline"
import { PassThrough } from "node:stream"

const stdin = new PassThrough()
Readline.emitKeypressEvents(stdin)
const name = await new Promise<string>((resolve) => {
  stdin.on("keypress", (_, key: { readonly name: string }) => resolve(key.name))
  stdin.write(" ")
})

const answer = await Effect.runPromise(
  Effect.gen(function*() {
    yield* TestTerminal.inputKey(name)
    yield* TestTerminal.inputKey("enter")
    return yield* Prompt.run(Prompt.Toggle({ message: "Verbose" }))
  }).pipe(Effect.provide(Layer.mergeAll(TestTerminal.layer(), FileSystem.layerNoop({}), Path.layer)))
)

console.log({ name, answer })
process.exitCode = answer ? 0 : 1
