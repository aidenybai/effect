/** Printing and parsing YAML, for the laws of this area. */
import * as Yaml from "effect/encoding/Yaml"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

/** Whether two values are the same, with NaN and -0. */
export const same = (a: unknown, b: unknown): boolean => {
  if (typeof a !== "object" || a === null || typeof b !== "object" || b === null) return Object.is(a, b)
  if (Array.isArray(a) !== Array.isArray(b)) return false
  const keys = Object.keys(a)
  return keys.length === Object.keys(b).length &&
    keys.every((key) => Object.hasOwn(b, key) && same((a as any)[key], (b as any)[key]))
}
/** Prints a value and parses it again. */
export const readsBack = (value: unknown, expected: unknown = value, indent: number = 2) => {
  const text = Result.getOrThrow(Yaml.stringify(value, { indent }))
  check(text.endsWith("\n"), "the output doesn't end with a line break")
  const again = Yaml.parse(text)
  check(Result.isSuccess(again) && same(again.success, expected), `${JSON.stringify(value)} is printed as ${text}`)
}

/** A string comes back wherever it stands: alone, as a key, as a value and as an item. */
export const stringReadsBack = (text: string) => {
  readsBack(text)
  readsBack({ [text]: text })
  readsBack([text, [text], { a: [text], b: { [text]: 0 } }])
}
