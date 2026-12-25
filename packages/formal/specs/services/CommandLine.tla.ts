// @mutant process/CommandLine.ts :: "\\".repeat(backslashes * 2 + 1) => "\\".repeat(backslashes + 1)
// @mutant process/CommandLine.ts :: return out + "\\".repeat(backslashes * 2) + "\"" => return out + "\\".repeat(backslashes) + "\""
// @mutant process/CommandLine.ts :: const posixSafe = /^[A-Za-z0-9_@+:,./-]+$/ => const posixSafe = /^[A-Za-z0-9_@+:,./~-]+$/
// @mutant process/CommandLine.ts :: /['\u2018\u2019\u201A\u201B]/g, "$&$&" => /[']/g, "$&$&"
import * as CommandLine from "effect/process/CommandLine"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

type Letter = "a" | "'" | "\"" | "\\" | " " | "$" | "~" | "\n" | "="

/** The words of a command line by the rules of the Microsoft C runtime, after the name of the program. */
const parseWindows = (line: string): ReadonlyArray<string> => {
  const words: Array<string> = []
  let word: string | undefined
  let isQuoted = false
  for (let i = 0; i < line.length; i++) {
    let backslashes = 0
    while (line[i] === "\\") {
      backslashes++
      i++
    }
    if (line[i] === "\"") {
      word = (word ?? "") + "\\".repeat(Math.floor(backslashes / 2))
      if (backslashes % 2 === 1) word += "\""
      else isQuoted = !isQuoted
      continue
    }
    if (backslashes > 0) word = (word ?? "") + "\\".repeat(backslashes)
    if (i === line.length) break
    if (!isQuoted && (line[i] === " " || line[i] === "\t")) {
      if (word !== undefined) words.push(word)
      word = undefined
    } else {
      word = (word ?? "") + line[i]
    }
  }
  if (word !== undefined) words.push(word)
  return words
}

/** The words of a command line that has only single-quoted strings, by the rules of PowerShell. */
const parsePowerShell = (line: string): ReadonlyArray<string> => {
  const words: Array<string> = []
  const isQuote = (char: string) => "'\u2018\u2019\u201A\u201B".includes(char)
  for (let i = 2; i < line.length; i++) {
    check(isQuote(line[i]), `an unquoted character in ${line}`)
    let word = ""
    for (i++; !isQuote(line[i]) || (line[i + 1] !== undefined && isQuote(line[i + 1])); i++) {
      check(i < line.length, `an open quote in ${line}`)
      if (isQuote(line[i])) i++
      word += line[i]
    }
    words.push(word)
    i++
  }
  return words
}

const isSame = (actual: ReadonlyArray<unknown>, expected: ReadonlyArray<string>, line: string) =>
  check(
    actual.length === expected.length && actual.every((word, index) => word === expected[index]),
    `${line} is ${actual.length} other words`
  )

/** Text without expressions, as a tagged template passes it. */
const parsePosix = (text: string) =>
  Result.getOrThrow(CommandLine.template([text] as unknown as TemplateStringsArray)) as ReadonlyArray<string>

/** `template` reads what `join` wrote, so no character of a word gets a meaning. */
export const posixRoundTrip = (a: Letter, b: Letter, c: Letter) => {
  for (const words of [[a + b + c], [a, b + c], [a + b, "", c]]) {
    const line = Result.getOrThrow(CommandLine.join(words))
    isSame(parsePosix(line), words, line)
  }
}

export const windowsRoundTrip = (a: Letter, b: Letter, c: Letter) => {
  for (const words of [[a + b + c], [a, b + c], [a + b, "", c]]) {
    const line = Result.getOrThrow(CommandLine.join(["program", ...words], { format: "windows" }))
    isSame(parseWindows(line.slice("program ".length)), words, line)
  }
}

export const powershellRoundTrip = (a: Letter | "\u2019", b: Letter | "\u2019", c: "a" | "'" | "\u2018") => {
  for (const words of [[a + b + c], [a, b + c], [a + b, "", c]]) {
    const line = Result.getOrThrow(CommandLine.join(words, { format: "powershell" }))
    isSame(parsePowerShell(line), words, line)
  }
}

/** A NUL ends a string for the operating system, so no format takes one. */
export const rejectsNul = (before: "" | "a", after: "" | "a", format: "posix" | "powershell" | "windows") => {
  const word = `${before}\0${after}`
  check(Result.isFailure(CommandLine.quote(word, { format })), "quoted a NUL")
  check(Result.isFailure(CommandLine.join(["a", word], { format })), "joined a NUL")
}

/** Interpolated values are never split or interpreted. */
export const templateKeepsValues = (a: Letter, b: Letter) => {
  const words = Result.getOrThrow(CommandLine.template`run ${a + b} x${a}y "${b}" ${[a, b]}`)
  isSame(words, ["run", a + b, `x${a}y`, b, a, b], "the template")
}
