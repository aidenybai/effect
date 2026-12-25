// @mutant cli/Prompt.ts :: const beforeCursor = state.value.slice(0, state.cursor - 1) => const beforeCursor = state.value.slice(0, state.value.length - 1)
// @mutant cli/Prompt.ts :: const cursor = state.cursor + input.length => const cursor = state.value.length + input.length
// @mutant cli/Prompt.ts :: rows += 1 + Math.floor(Math.max(line.length - 1, 0) / columns) => rows += 1 + Math.floor(line.length / columns)
import * as Prompt from "effect/cli/Prompt"
import * as Effect from "effect/Effect"
import { check } from "../../src/World.ts"
import { ask } from "./cliAsk.ts"
import { draw } from "./cliScreen.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

type Edit = "a" | "backspace" | "left" | "right" | "home" | "^e" | "^u"

/**
 * A text prompt is an editor of one line. The letters are ASCII: backspace cuts an emoji in half, see
 * services-cli-prompt-backspace-half-emoji.
 */
export const editsText = (first: Edit, second: Edit, third: Edit) => {
  const keys = [first, second, third]
  // Two stacks, one on each side of the cursor.
  const before = ["x", "y"]
  const after: Array<string> = []
  for (const key of keys) {
    if (key === "backspace") before.pop()
    else if (key === "left") after.push(...before.splice(-1))
    else if (key === "right") before.push(...after.splice(-1))
    else if (key === "home") after.push(...before.splice(0).reverse())
    else if (key === "^e") before.push(...after.splice(0).reverse())
    else if (key === "^u") {
      before.length = 0
      after.length = 0
    } else before.push(key)
  }
  const text = [...before, ...after.reverse()].join("")
  const { answer } = ask(Prompt.String({ message: "m", default: "xy" }), [...keys, "enter"])
  check(answer?.value === text, `${keys.join()}: ${answer?.value} instead of ${text}`)
}

type Digit = "1" | "0" | "-" | "down" | "backspace"

/** The answer is the number that was typed, and never out of bounds. Short ones: services-cli-prompt-long-integer. */
export const readsIntegers = (first: Digit, second: Digit, third: Digit) => {
  const keys = [first, second, third]
  let text = ""
  for (const key of keys) {
    const isEmpty = text === "" || text === "-"
    if (key === "backspace") text = text.slice(0, -1)
    else if (key === "down") text = String(isEmpty ? -1 : Number(text) - 1)
    else if (key === "-") text = text === "" ? "-" : text
    // A zero in front goes away, but not the sign.
    else text = text === "0" ? key : text === "-0" ? `-${key}` : text + key
  }
  const value = text === "" || text === "-" ? undefined : Number(text)
  const { answer } = ask(Prompt.Int({ message: "m", min: -10, max: 100 }), [...keys, "enter"])
  const expected = value !== undefined && value >= -10 && value <= 100 ? value : undefined
  check(answer?.value === expected, `${keys.join()}: ${answer?.value} instead of ${expected}`)
}

type Long = 1 | 72 | 75 | 76 | 77 | 78 | 160

/**
 * A new frame replaces the one before: what was above the prompt stays, and no line of an earlier frame does. The
 * error has no blank line: services-cli-prompt-blank-error-line.
 */
export const redraws = (
  length: Long,
  error: "bad" | "one\ntwo" | "80" | "81",
  first: "enter" | "a" | "backspace"
) => {
  const message = error === "80" || error === "81" ? "e".repeat(Number(error) - 2) : error
  const { output } = ask(
    Prompt.String({ message: "Q", default: "x".repeat(length), validate: () => Effect.fail(message) }),
    ["enter", first, "a"]
  )
  const lines = draw(`before\n${output}`, 80).split("\n")
  const screen = lines.join("|")
  check(lines[0] === "before", `erases what isn't its own: ${screen}`)
  check(screen.split("Q").length === 2, `shows two frames: ${screen}`)
  check(!screen.includes("bad") && !screen.includes("two") && !screen.includes("e".repeat(9)), `error: ${screen}`)
}
