// @mutant cli/Prompt.ts :: if (selectedCount === selectableCount) { => if (selectedCount > 0) {
// @mutant cli/Prompt.ts :: if (options.max !== undefined && selectedCount > options.max) { => if (options.max !== undefined && selectedCount >= options.max) {
// @mutant cli/Prompt.ts :: if (filtered.includes(state.index)) { => if (true) {
import * as Prompt from "effect/cli/Prompt"
import { check } from "../../src/World.ts"
import { ask } from "./cliAsk.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

type Move = "up" | "down" | "tab"

const choices = [
  { title: "one", value: 1 },
  { title: "two", value: 2, disabled: true },
  { title: "three", value: 3 }
]

/** The keys go around the choices, and a disabled one can't be chosen. */
export const selects = (first: Move, second: Move, third: Move, isAutoComplete: boolean) => {
  const keys = [first, second, third]
  const index = keys.reduce((sum, key) => sum + (key === "up" ? 2 : 1), 0) % 3
  const options = { message: "m", choices }
  const { answer } = ask(isAutoComplete ? Prompt.AutoComplete(options) : Prompt.Select(options), [...keys, "enter"])
  check(answer?.value === (index === 1 ? undefined : index + 1), `${keys.join()}: ${answer?.value}`)
}

type Letter = "o" | "t" | "e" | "backspace" | "down"

/** The answer has the letters that were typed. Nothing is chosen when no choice has them. */
export const completes = (first: Letter, second: Letter, third: Letter) => {
  const keys = [first, second, third]
  let query = ""
  let index = 0
  for (const key of keys) {
    const matching = choices.map(({ title }, at) => title.includes(query) ? at : -1).filter((at) => at !== -1)
    if (key === "down") {
      if (matching.length > 0) index = matching[(matching.indexOf(index) + 1) % matching.length]
      continue
    }
    if (key === "backspace") query = query.slice(0, -1)
    else query += key
    const left = choices.findIndex(({ title }) => title.includes(query))
    if (left === -1) index = 0
    else if (!choices[index].title.includes(query)) index = left
  }
  const isChosen = choices[index].title.includes(query) && choices[index].disabled !== true
  const { answer } = ask(Prompt.AutoComplete({ message: "m", choices }), [...keys, "enter"])
  check(answer?.value === (isChosen ? choices[index].value : undefined), `${keys.join()}: ${answer?.value}`)
}

type Pick = "all" | "invert" | "one" | "two" | "three"

/** The first two rows select all, or none if all are selected, and invert. Between `min` and `max` are accepted. */
export const selectsMany = (first: Pick, second: Pick, min: 0 | 1 | 2, max: 1 | 2) => {
  const rows = ["all", "invert", "one", "two", "three"]
  const picks = [first, second]
  let picked: ReadonlyArray<number> = []
  const keys: Array<string> = []
  let row = 0
  for (const pick of picks) {
    const next = rows.indexOf(pick)
    keys.push(...Array.from({ length: (next - row + 5) % 5 }, () => "down"), "space")
    row = next
    if (pick === "all") picked = picked.length === 2 ? [] : [1, 3]
    else if (pick === "invert") picked = [1, 3].filter((value) => !picked.includes(value))
    else if (pick !== "two") {
      const value = pick === "one" ? 1 : 3
      picked = picked.includes(value) ? picked.filter((item) => item !== value) : [...picked, value].sort()
    }
  }
  const { answer } = ask(Prompt.MultiSelect({ message: "m", choices, min, max }), [...keys, "enter"])
  const isAccepted = picked.length >= min && picked.length <= max
  check(answer?.value.join() === (isAccepted ? picked.join() : undefined), `${picks.join()}: ${answer?.value.join()}`)
}

/** The space key of a terminal is named `space`, and then it only beeps: services-cli-toggle-space-key. */
export const switches = (
  first: "left" | "right" | "tab",
  second: "left" | "right" | "tab",
  key: "y" | "n" | "Y" | "N" | "enter",
  initial: boolean
) => {
  const isOn = [first, second].reduce((value, name) => name === "tab" ? !value : name === "left", initial)
  check(ask(Prompt.Toggle({ message: "m", initial }), [first, second, "enter"]).answer?.value === isOn, "toggle")
  const { answer } = ask(Prompt.Confirm({ message: "m", initial }), ["x", key])
  check(answer?.value === (key === "enter" ? initial : key.toLowerCase() === "y"), `confirm ${key}`)
}
