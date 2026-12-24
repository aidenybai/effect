// @heap 10000
// @mutant encoding/Yaml.ts :: key === "<<" ? doubleQuote(key) : printSingleLine(key) => printSingleLine(key)
// @mutant encoding/Yaml.ts :: trailing === 1 ? "|" : "|+" => "|"
// @mutant encoding/Yaml.ts :: blankLines === 0 ? " " => blankLines === 0 ? ""
import * as Yaml from "effect/encoding/Yaml"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"
import { readsBack, same, stringReadsBack } from "./yaml.ts"

type Style = "plain" | "single" | "double" | "literal" | "flow" | "commented" | "anchored" | "tagged"
type Eol = "\n" | "\r\n"

/** The ways to write a string that YAML 1.2.2 has mean the same string. */
export const stylesAgree = (style: Style, place: "root" | "value" | "item" | "nested", eol: Eol) => {
  const text = "a b"
  const written = {
    plain: text,
    single: `'${text}'`,
    double: `"a\\x20b"`,
    literal: `|-${eol}      ${text}`,
    flow: `a${eol}      b`,
    commented: `${text} # ${text}`,
    anchored: `&x ${text}`,
    tagged: `!!str ${text}`
  }[style]
  const [source, value] = {
    root: [written, text],
    value: [`k: ${written}`, { k: text }],
    item: [`- ${written}${eol}- 1`, [text, 1]],
    nested: [`k:${eol}  - l: ${written}${eol}    m: 1${eol}`, { k: [{ l: text, m: 1 }] }]
  }[place] as [string, unknown]
  const result = Yaml.parse(source)
  check(Result.isSuccess(result) && same(result.success, value), `${JSON.stringify(source)} has another value`)
}

type Leaf =
  | "null"
  | "yes"
  | "zero"
  | "negative"
  | "float"
  | "huge"
  | "infinite"
  | "nan"
  | "text"
  | "empty"
  | "list"
  | "map"
const leaves: Record<Leaf, unknown> = {
  null: null,
  yes: true,
  zero: -0,
  negative: -12,
  float: 1.5e-7,
  huge: 1e21,
  infinite: -Infinity,
  nan: NaN,
  text: "a\n b\n",
  empty: "",
  list: [],
  map: {}
}
type Shape = "leaf" | "list" | "map" | "lists" | "maps" | "mixed"
const shapeOf = (shape: Shape, a: unknown, b: unknown): unknown => {
  switch (shape) {
    case "leaf":
      return a
    case "list":
      return [a, b]
    case "map":
      return { a, "b c": b }
    case "lists":
      return [[a, [b]], [], [[a]]]
    case "maps":
      return { a: { a, b: { b } }, c: {}, d: a }
    case "mixed":
      return [{ a: [a, { b }], c: [] }, b, [{ a }, b]]
  }
}

export const valuesReadBack = (shape: Shape, a: Leaf, b: Leaf, indent: 1 | 2 | 5) => {
  const value = shapeOf(shape, leaves[a], leaves[b])
  readsBack(value, value, indent)
}

/** A stream of documents comes back as the list of them. */
export const documentsReadBack = (a: Leaf, b: Leaf, shape: Shape) => {
  const values = [leaves[a], shapeOf(shape, leaves[b], leaves[a]), leaves[b]]
  const again = Yaml.parseAll(Result.getOrThrow(Yaml.stringifyAll(values)))
  check(Result.isSuccess(again) && same(again.success, values), "the documents don't read back")
}

/** `undefined` disappears from mappings and is null in sequences, as in JSON. */
export const undefinedIsLikeJson = (a: Leaf) => {
  readsBack({ a: leaves[a], b: undefined }, { a: leaves[a] })
  readsBack([undefined, leaves[a]], [null, leaves[a]])
}

type Word =
  | "null"
  | "true"
  | "False"
  | "1e3"
  | "0x1f"
  | "0o7"
  | ".inf"
  | "-.INF"
  | ".nan"
  | "+1"
  | "1."
  | "..."
  | "---"
  | "<<"
  | "__proto__"
  | "{}"
  | "- a"
  | "a: b"
  | "? a"
  | "%YAML 1.2"
  | ""
  | "0b1"
  | "1_0"
  | "NULL"

/** Text that another type is written with stays text. */
export const wordsReadBack = (word: Word, before: "" | " " | "a\n", after: "" | " " | "\n" | "\na" | "\n\n") =>
  stringReadsBack(before + word + after)

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
