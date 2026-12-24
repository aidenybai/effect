// @heap 10000
// @mutant encoding/Yaml.ts :: if (index + 1 === text.length || isSpaceCode => if (isSpaceCode
// @mutant encoding/Yaml.ts :: code === 0x09 || code === 0x0a || code === 0x0d => code === 0x09 || code === 0x0d
import * as Yaml from "effect/encoding/Yaml"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"
import { readsBack, stringReadsBack } from "./yaml.ts"

type Char = "a" | "1" | " " | "-" | ":" | "#" | "'" | "\"" | "\n" | "|" | "&" | "[" | "," | "~" | "." | "\t" | "%" | "?"
type Rare = "\u0000" | "\r" | "\u0085" | "\u2028" | "\ufeff" | "\u00a0" | "é" | "\\" | "@" | "`" | "}" | ">" | "=" | "!"

export const rareStringsReadBack = (a: Rare, b: Char | Rare) => {
  stringReadsBack(a + b)
  stringReadsBack(b + a)
}

export const stringsReadBack = (a: Char, b: Char, c: "" | "a" | " " | "\n" | ":" | "#") => stringReadsBack(a + b + c)

/** Every text gives a Result, and what it parses to reads back. */
export const parsedValuesReadBack = (a: Char, b: Char, c: Char) => {
  const result = Yaml.parse(a + b + c)
  if (Result.isSuccess(result)) readsBack(result.success)
}

type Indicator = "," | "]" | "}" | "@" | "`" | "%"

/**
 * A plain scalar can't start with an indicator. `parse` accepts all of these but `%`, see
 * `repros/bugs/schema-yaml-indicators.ts`, so the law only covers that one.
 */
export const indicatorsAreRejected = (indicator: Exclude<Indicator, "," | "]" | "}" | "@" | "`">) => {
  for (const text of [`${indicator}a`, `- ${indicator}a`, `a: ${indicator}`]) {
    check(Result.isFailure(Yaml.parse(text)), `${text} is accepted`)
  }
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
