// @heap 10000
// @mutant encoding/Jsonc.ts :: stripped += input.slice(start, slash) + " " => stripped += input.slice(start, slash)
// @mutant encoding/Ini.ts :: const last = parts.pop()! => const last = parts.shift()!
// @mutant encoding/Toml.ts :: (this.explicitTables.has(table) || this.dottedTables.has(table)) => this.explicitTables.has(table)
import * as Ini from "effect/encoding/Ini"
import * as Json5 from "effect/encoding/Json5"
import * as Jsonc from "effect/encoding/Jsonc"
import * as Toml from "effect/encoding/Toml"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

const show = (value: unknown): string => JSON.stringify(value)

/** What `JSON.parse` makes of a text, or `undefined` when it rejects the text. */
const parseJson = (text: string): string | undefined => {
  try {
    return show(JSON.parse(text))
  } catch {
    return undefined
  }
}

const parsed = (result: Result.Result<unknown, unknown>): string | undefined =>
  Result.isSuccess(result) ? show(result.success) : undefined

type Token = "{" | "}" | "[" | "]" | "," | ":" | "1" | "\"//\"" | " " | "tru" | "\"\\\"/*\""

export const jsoncIsJson = (a: Token, b: Token, c: Token, d: Token) => {
  const text = a + b + c + d
  check(parsed(Jsonc.parse(text)) === parseJson(text), "Jsonc and JSON.parse disagree")
}

export const json5ReadsJson = (a: Token, b: Token, c: Token) => {
  const text = a + b + c
  const json = parseJson(text)
  check(json === undefined || parsed(Json5.parse(text)) === json, "Json5 and JSON.parse disagree")
}

type Value = "1" | "\"a//b\"" | "\"/*\"" | "[1,2]" | "{\"k\":null}" | "-0.5e1" | "tru" | "\"\\\"//\""
type Comment = "//\"\n" | "/*\"*/" | "/***/" | "// */\r\n" | "/*\n//*/"

export const commentsAreSpaces = (value: Value, a: Comment, b: Comment, c: Comment) => {
  const text = `{${a}"x"${b}:${value}${c}}`
  const expected = parseJson(`{ "x" :${value} }`)
  check(parsed(Jsonc.parse(text)) === expected, "a comment changes what Jsonc reads")
  check(parsed(Json5.parse(text)) === expected, "a comment changes what Json5 reads")
}

export const commentsSplitTokens = (a: "1" | "tr" | "-", b: "2" | "ue" | "3", comment: Comment) => {
  check(Result.isFailure(Jsonc.parse(a + comment + b)), "a comment joins the tokens around it")
  check(Result.isFailure(Json5.parse(a + comment + b)), "a comment joins the tokens around it")
}

type Character = "a" | "\"" | "'" | "\\" | "\n" | "\r\n" | "\t" | "\0" | "#" | ";" | "é" | "\u2028" | " "

export const quotedStringsRoundTrip = (a: Character, b: Character, c: Character) => {
  const text = a + b + c
  const quoted = JSON.stringify(text)
  const expected = show({ k: text })
  check(parsed(Json5.parse(`{k: ${quoted}}`)) === expected, "Json5 changes a string")
  check(parsed(Jsonc.parse(`{"k": ${quoted}}`)) === expected, "Jsonc changes a string")
  check(parsed(Toml.parse(`k = ${quoted}`)) === expected, "Toml changes a string")
  check(parsed(Toml.parse(`k = """\n${quoted.slice(1, -1)}"""`)) === expected, "Toml changes a long string")
  // Like the ini package, Ini.parse skips a line with U+2028 in it.
  if (text.includes("\u2028")) return
  check(show(Ini.parse(`k = ${quoted}`)) === expected, "Ini changes a string")
  check(show(Ini.parse(`${quoted} = 1`)) === show({ [text]: "1" }), "Ini changes a key")
}

type Scalar =
  | "1"
  | "-1_0"
  | "0x1f"
  | "0b11"
  | "0o17"
  | "1e3"
  | "\"]#\""
  | "'\\'"
  | "true"
  | "07:32"
  | "[1, {a = 2}, # ]\n3,]"

export const tomlTablesAgree = (value: Scalar, gap: "" | " " | "\t") => {
  const expected = parsed(Toml.parse(`a = {b = {c = ${value}}}`))
  check(expected !== undefined, "the value is rejected")
  for (
    const text of [
      `a.b.c${gap}=${gap}${value}`,
      `a${gap}.${gap}"b".'c' = ${value} # c`,
      `[a.b]\nc = ${value}`,
      `[${gap}a${gap}]${gap}\r\nb.c = ${value}\r\n`,
      `[a]\nb = {${gap}c${gap}=${value}${gap}}`,
      `a = {b.c = ${value},\n}`
    ]
  ) check(parsed(Toml.parse(text)) === expected, "two ways to write a table differ")
}

export const tomlReadsNumbers = (n: 0 | 1 | 7 | 8 | 255, sign: "" | "+" | "-") => {
  const text = String(n)
  const expected = show({ n: sign === "-" ? -n : n })
  const grouped = text.split("").join("_")
  check(parsed(Toml.parse(`n = ${sign}${text}`)) === expected, "a decimal integer changes")
  check(parsed(Toml.parse(`n = ${sign}${grouped}`)) === expected, "an underscore changes an integer")
  check(parsed(Toml.parse(`n = ${sign}${text}.0`)) === expected, "a float changes")
  for (const [prefix, radix] of [["0x", 16], ["0o", 8], ["0b", 2]] as const) {
    const result = Toml.parse(`n = ${sign}${prefix}${n.toString(radix)}`)
    check(sign === "" ? parsed(result) === expected : Result.isFailure(result), "a prefixed integer changes")
  }
  check(Result.isFailure(Toml.parse(`n = ${sign}0${text}`)), "a leading zero is accepted")
}

type First = "a.b = 1" | "a = {b = 1}" | "[a]\nb = 1" | "[a.b]" | "[[a.b]]" | "[a.b.c]" | "a.b.c = 1"
type Second = "[a]\nb = 2" | "[a.b]" | "[[a.b]]"

export const tomlRejectsRedefinition = (first: First, second: Second) => {
  const isAllowed = (first === "[[a.b]]" && second === "[[a.b]]") || (first === "[a.b.c]" && second === "[a.b]")
  check(Result.isSuccess(Toml.parse(`${first}\n${second}`)) === isAllowed, "a table is defined twice, or not extended")
}

type Name = "a" | "b" | "c d" | "__proto__"

export const iniSectionsNest = (outer: Name, inner: Name, key: Name, line: "\n" | "\r\n" | "\n\n") => {
  const parse = (text: string) => Ini.parse(text) as any
  const text = `; c${line}[${outer}.${inner}]${line}${key} = v ; c${line}list[] = 1${line}list[] = true`
  const table = parse(text)[outer]?.[inner]
  if (outer === "__proto__" || inner === "__proto__") {
    check(!["a", "b", "c d"].some((name) => name in {}), "a prototype changes")
    return
  }
  check(show(table.list) === "[\"1\",true]", "a list changes")
  check(key === "__proto__" ? !Object.hasOwn(table, key) : table[key] === "v", "a value changes")
}

/**
 * The laws only change the `lastIndex` of regular expressions, so one state covers them.
 *
 * @view
 */
export const view = () => 0
