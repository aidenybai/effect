/**
 * A prompt clears its last frame before it draws the next one. An error of `validate` with a blank line in it is
 * counted as one line less than it takes, so the clearing starts one line too high: the last line of the error stays
 * on the screen, and the line above the prompt, which isn't the prompt's, is erased.
 *
 * Prints the screen after a rejected answer and one more key. The line `$ deploy` should still be above the prompt, and
 * nothing of the error should be left under it.
 */
import * as Prompt from "effect/cli/Prompt"
import * as Effect from "effect/Effect"
import * as FileSystem from "effect/FileSystem"
import * as Layer from "effect/Layer"
import * as Path from "effect/Path"
import * as TestTerminal from "effect/testing/TestTerminal"

/** What a terminal shows, for the control sequences that prompts use and lines that don't wrap. */
const draw = (output: string) => {
  const rows: Array<string> = [""]
  let [row, column, saved] = [0, 0, [0, 0]]
  // oxlint-disable-next-line no-control-regex -- it reads the control sequences of a terminal
  for (const [, count, command, char] of output.matchAll(/\x1b\[([?\d;]*)([A-Za-z])|([^])/g)) {
    if (char === "\n") [row, column] = [row + 1, 0]
    else if (char !== undefined && char !== "\x07") {
      rows[row] = (rows[row] ?? "").padEnd(column).slice(0, column) + char + (rows[row] ?? "").slice(column + 1)
      column++
    } else if (command === "A") row = Math.max(0, row - Number(count || 1))
    else if (command === "B") row += Number(count || 1)
    else if (command === "G") column = Number(count || 1) - 1
    else if (command === "K") rows[row] = ""
    else if (command === "s") saved = [row, column]
    else if (command === "u") [row = 0, column = 0] = saved
  }
  return Array.from(rows, (line) => (line ?? "").trimEnd()).join("\n").trimEnd()
}

const output = await Effect.runPromise(
  Effect.gen(function*() {
    yield* TestTerminal.inputKey("enter")
    yield* TestTerminal.inputText("a")
    yield* Effect.exit(Prompt.run(
      Prompt.String({ message: "Name", validate: () => Effect.fail("Not allowed.\n\nUse another name.") })
    ))
    return yield* TestTerminal.output
  }).pipe(Effect.provide(Layer.mergeAll(TestTerminal.layer(), FileSystem.layerNoop({}), Path.layer)))
)

const screen = draw(`$ deploy\n${output.join("")}`)
console.log(screen)
process.exitCode = screen.startsWith("$ deploy\n") && !screen.includes("Use another") ? 0 : 1
