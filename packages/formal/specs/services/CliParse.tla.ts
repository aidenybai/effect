// @mutant cli/internal/lexer.ts :: trailingOperands: argv.slice(endIndex + 1) => trailingOperands: argv.slice(endIndex)
// @mutant cli/internal/parser.ts :: value: literal ?? "true", => value: literal ?? "false",
import * as Argument from "effect/cli/Argument"
import * as Command from "effect/cli/Command"
import * as Flag from "effect/cli/Flag"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Option from "effect/Option"
import { check, World } from "../../src/World.ts"
import { environment } from "./cliSupport.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

interface Input {
  readonly verbose: boolean
  readonly name: string | undefined
  readonly tags: ReadonlyArray<string>
  readonly files: ReadonlyArray<string>
}

/** Runs a command and returns what its handler got, or undefined for an error of usage. */
const parse = (args: ReadonlyArray<string>): Input | undefined => {
  const world = new World()
  let input: Input | undefined = undefined as Input | undefined
  const command = Command.make("tool", {
    verbose: Flag.Boolean("verbose").pipe(Flag.withAlias("v"), Flag.withDefault(false)),
    name: Flag.String("name").pipe(Flag.withAlias("n"), Flag.optional),
    tags: Flag.String("tag").pipe(Flag.withAlias("t"), Flag.atMost(2)),
    files: Argument.String("file").pipe(Argument.variadic())
  }, (config) =>
    Effect.sync(() => {
      input = { ...config, name: Option.getOrUndefined(config.name) }
    }))
  const exit = world.syncExit(Command.runWith(command, { version: "1" })(args).pipe(Effect.provide(environment)))
  return Exit.isSuccess(exit) ? input : undefined
}

type Word =
  | "a"
  | "-v"
  | "--verbose"
  | "--no-verbose"
  | "--name"
  | "--name=x=y"
  | "-n"
  | "-t"
  | "-vn"
  | "--"
  | "true"
  | "-1"

/** The same rules, written from the docs: a name takes the next word unless it's a flag, and `--` ends the flags. */
const expected = (words: ReadonlyArray<Word>): Input | undefined => {
  let verbose: Array<boolean> = []
  const names: Array<string> = []
  const tags: Array<string> = []
  const files: Array<string> = []
  const end = words.indexOf("--")
  const before = end === -1 ? words : words.slice(0, end)
  const isValue = (word: Word | undefined) => word === "a" || word === "true" || word === "-1"
  for (let index = 0; index < before.length; index++) {
    const word = before[index]
    const next = before[index + 1]
    switch (word) {
      case "-v":
      case "--verbose":
        verbose = verbose.concat(true)
        if (next === "true") index++
        break
      case "--no-verbose":
        if (next === "true") return undefined
        verbose = verbose.concat(false)
        break
      case "--name=x=y":
        names.push("x=y")
        break
      case "-vn":
      case "--name":
      case "-n":
      case "-t":
        if (word === "-vn") verbose = verbose.concat(true)
        if (!isValue(next)) return undefined
        ;(word === "-t" ? tags : names).push(next)
        index++
        break
      default:
        files.push(word)
    }
  }
  if (verbose.length > 1 || names.length > 1 || tags.length > 2) return undefined
  return {
    verbose: verbose[0] ?? false,
    name: names[0],
    tags,
    files: end === -1 ? files : [...files, ...words.slice(end + 1)]
  }
}

const compare = (words: ReadonlyArray<Word>) => {
  const [actual, wanted] = [parse(words), expected(words)]
  check(JSON.stringify(actual) === JSON.stringify(wanted), `${words.join(" ")}: ${JSON.stringify([actual, wanted])}`)
}

// Three words at a time, for the memory of a check.
export const parsesSwitches = (first: "-v" | "--verbose" | "--no-verbose", second: Word) =>
  compare([first, second, "a"])

export const parsesNames = (first: "--name" | "--name=x=y" | "-n", second: Word) => compare([first, second, "a"])

export const parsesTags = (first: "-t" | "-vn" | "--", second: Word) => compare([first, second, "a"])

export const parsesFiles = (first: "a" | "true" | "-1", second: Word) => compare([first, second, "a"])

/** Every order of the flags and the files gives the same values. */
export const ignoresOrder = (position: 0 | 1 | 2 | 3, isShort: boolean, isInline: boolean) => {
  const flag = isInline ? [isShort ? "-n=x" : "--name=x"] : [isShort ? "-n" : "--name", "x"]
  const files = ["a", "b", "c"]
  const input = parse([...files.slice(0, position), ...flag, ...files.slice(position)])
  check(input?.name === "x" && input.files.join() === "a,b,c", JSON.stringify(input))
}

/** What follows `--` reaches the command as it is, even words that look like flags. */
export const keepsOperands = (word: Word) => {
  const input = parse(["--", word, "-v"])
  check(input?.files.join() === [word, "-v"].join() && !input.verbose, JSON.stringify(input))
}
