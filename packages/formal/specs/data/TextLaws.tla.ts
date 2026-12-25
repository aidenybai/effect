// @mutant String.ts :: self.slice(self.length - Math.min(Count.normalize(n), self.length), Infinity) => self.slice(self.length - Count.normalize(n), Infinity)
// @mutant String.ts :: (toUpperCase(first) + self.slice(first.length)) => (toUpperCase(first) + self.slice(1))
// @mutant String.ts :: "$1\0$2" => "$1$2"
// @mutant String.ts :: while (result.charAt(end - 1) === "\0") { => while (result.charAt(end) === "\0") {
// @mutant String.ts :: line.charAt(index) === marginChar => line.charAt(index) !== marginChar
// @mutant RegExp.ts :: string.replace(/[/\\^$*+?.()|[\]{}]/g, "\\$&") => string.replace(/[/\\^$*?.()|[\]{}]/g, "\\$&")
// @mutant String.ts :: i >= 0 ? Option.some(i) => i > 0 ? Option.some(i)
import * as Option from "effect/Option"
import * as Order from "effect/Order"
import * as RegExp from "effect/RegExp"
import * as String from "effect/String"
import * as Symbol from "effect/Symbol"
import { check } from "../../src/World.ts"
import { forgetLastMatch } from "./Caches.ts"

forgetLastMatch()

/** With characters of two code units, a lone half of one, a combining mark, and characters that change their length. */
const texts: ReadonlyArray<string> = [
  "",
  "a",
  "ab",
  "aba",
  " a b\t",
  "\u00a0\ufeff",
  "\u{1f600}a",
  "a\ud83d",
  "\ude00\ud83d",
  "e\u0301",
  "\u00df\u0130",
  "\u{10428}b",
  "a+b*c",
  "$&"
]
const counts = [0, 1, 2, 3, 1.9, -1, NaN, Infinity]

const isHalf = (c: string) => c.length === 1 && c >= "\ud800" && c <= "\udfff"

const takesPieces = (self: string) => {
  for (const n of counts) {
    const whole = n > 0 ? Math.min(Math.floor(n), self.length) : 0
    check(String.takeLeft(self, n) === self.substring(0, whole), `takeLeft ${n}`)
    check(String.takeRight(self, n) === self.substring(self.length - whole), `takeRight ${n}`)
    check(String.takeLeft(self, whole) + String.takeRight(self, self.length - whole) === self, `both parts at ${n}`)
    if (n === Infinity) continue
    const repeated = String.repeat(self, n)
    const times = n > 0 ? Math.floor(n) : 0
    check(repeated.length === self.length * times, `repeat ${n}`)
    check(String.repeat(self, times + 1) === String.concat(repeated, self), `once more than ${n}`)
    const start = String.padStart(self, whole + 2, "xy")
    const end = String.padEnd(self, whole + 2, "xy")
    check(start.length === Math.max(self.length, whole + 2) && String.endsWith(start, self), `padStart ${n}`)
    check(end.length === start.length && String.startsWith(end, self), `padEnd ${n}`)
  }
}

const reads = (self: string) => {
  check(String.isEmpty(self) === (String.length(self) === 0), "isEmpty")
  check(String.isNonEmpty(self) === !String.isEmpty(self), "isNonEmpty")
  check(String.hasNonWhitespace(self) === (String.trim(self) !== ""), "hasNonWhitespace is about what trim leaves")
  check(String.trim(self) === String.trimStart(String.trimEnd(self)), "trim is trimStart and trimEnd")
  check(String.trim(String.trim(self)) === String.trim(self), "trim twice is as once")
  for (let i = -1; i <= self.length; i++) {
    const isInside = i >= 0 && i < self.length
    const read: ReadonlyArray<Option.Option<unknown>> = [
      String.charAt(self, i),
      String.charCodeAt(self, i),
      String.codePointAt(self, i)
    ]
    check(read.every((option) => Option.isSome(option) === isInside), `a character at ${i}`)
    check(!isInside || Option.getOrThrow(String.at(self, i)) === self[i], `at ${i}`)
    check(!isInside || Option.getOrThrow(String.charAt(self, i)) === self[i], `charAt ${i}`)
  }
  check(Option.getOrElse(String.at(self, -1), () => "") === String.takeRight(self, 1), "at counts from the end below 0")

  const formed = String.toWellFormed(self)
  check(String.isWellFormed(formed) && formed.length === self.length, "toWellFormed is well formed")
  check(String.isWellFormed(self) === (formed === self), "and keeps what is")
  check(String.isWellFormed(self) === !Array.from(self).some(isHalf), "no half of a pair is alone")

  const [first = "", ...rest] = self
  check(String.capitalize(self) === first.toUpperCase() + rest.join(""), "capitalize is about the first character")
  check(String.uncapitalize(self) === first.toLowerCase() + rest.join(""), "uncapitalize too")
}

const findsAndSplits = (self: string, that: string) => {
  const joined = String.concat(self, that)
  check(joined === String.ReducerConcat.combine(self, that), "ReducerConcat")
  check(String.startsWith(joined, self) && String.endsWith(joined, that), "both ends of concat")
  const first = String.indexOf(self, that)
  const last = String.lastIndexOf(self, that)
  const isIn = String.includes(self, that)
  check(Option.isSome(first) === isIn && Option.isSome(last) === isIn, "includes means that it has an index")
  if (Option.isSome(first) && Option.isSome(last)) {
    check(first.value <= last.value, "the first index")
    for (const i of [first.value, last.value]) {
      check(String.slice(self, i, i + that.length) === that, "that is at the index")
      check(
        String.startsWith(self, that, i) && String.endsWith(self, that, i + that.length),
        "and starts and ends there"
      )
    }
    check(
      !String.includes(String.takeLeft(self, first.value + that.length - 1), that) || that === "",
      "nothing is before"
    )
  }
  if (that !== "") {
    const parts = String.split(self, that)
    check(parts.join(that) === self, "split and join")
    check(!parts.some((part) => String.includes(part, that)), "no separator in a part")
    check(String.replaceAll(self, that, "-") === parts.join("-"), "replaceAll is split and join")
  }
  check(String.Order(self, that) === (self < that ? -1 : self > that ? 1 : 0), "Order is on code units")
  check(String.Equivalence(self, that) === (self === that), "Equivalence")
  check(String.Order(self, that) === Order.flip(String.Order)(self, that) * -1 || self === that, "Order flips")
  check(String.localeCompare(self, self) === 0, "localeCompare is reflexive")

  // An escaped text matches itself and nothing else
  const pattern = new RegExp.RegExp(`^${RegExp.escape(that)}$`)
  check(pattern.test(that) && pattern.test(self) === (self === that), "escape")
  check(new RegExp.RegExp(RegExp.escape(that), "u").test(that), "escape with the flag u")
  forgetLastMatch()
}

/** All names of up to four of these characters. */
const letters = ["a", "B", "1", "_", "-"]
const names: ReadonlyArray<string> = letters.flatMap((a) =>
  ["", ...letters].flatMap((b) => ["", ...letters].flatMap((c) => b === "" && c !== "" ? [] : [a + b + c]))
).concat(["aBCd", "ABcd", "a1b2", "A-B_c", "--a--", "ab_cd", "\u00c9a\u00c9", "a\u0301B", "1a\u4e2d"])

const convertsCase = (name: string) => {
  const isWord = /^[\p{L}\p{M}\p{N}]*$/u
  const plain = (text: string) => text.replace(/[_-]/g, "").toLowerCase()
  const snake = String.snakeCase(name)
  const kebab = String.kebabCase(name)
  const constant = String.constantCase(name)
  for (const [text, delimiter] of [[snake, "_"], [kebab, "-"], [constant, "_"]] as const) {
    check(plain(text) === plain(name), `keeps the letters: ${name}`)
    const words = text.split(delimiter)
    check(
      text === "" || words.every((word) => word !== "" && isWord.test(word)),
      `one delimiter between words: ${name}`
    )
  }
  check(snake === snake.toLowerCase() && kebab === snake.replaceAll("_", "-"), `kebabCase and snakeCase: ${name}`)
  check(constant === snake.toUpperCase(), `constantCase and snakeCase: ${name}`)
  check(String.snakeCase(snake) === snake && String.kebabCase(kebab) === kebab, `twice is as once: ${name}`)
  check(String.constantCase(constant) === constant, `twice is as once: ${name}`)
  const starts =
    name.match(/(?:\p{Ll}(?=\p{M}*[\p{Lu}\p{N}])|\p{N}(?=\p{L})|\p{Lu}(?=\p{N})|\p{Lu}(?=\p{Lu}\p{M}*\p{Ll}))/gu)
      ?.length ?? 0
  const delimiters = name.match(/[\p{L}\p{M}\p{N}](?=[_-]+[\p{L}\p{M}\p{N}])/gu)?.length ?? 0
  check(name === "" || snake.split("_").length === 1 + starts + delimiters, `the number of words: ${name}`)
  check(String.snakeCase(kebab) === snake && String.snakeCase(constant) === snake, `the words stay: ${name}`)

  const pascal = String.pascalCase(name)
  check(plain(pascal) === plain(name) && isWord.test(pascal), `pascalCase: ${name}`)
  check(String.uncapitalize(pascal) === String.camelCase(name), `camelCase and pascalCase: ${name}`)
  check(pascal === String.capitalize(pascal), `the first letter is upper case: ${name}`)
  forgetLastMatch()
}

const convertsNames = (name: string) => {
  // For names in the case that they are for
  if (/^[a-z][a-zA-Z0-9]*$/.test(name)) {
    check(String.snakeToCamel(String.camelToSnake(name)) === name, `camel, snake, camel: ${name}`)
  }
  if (/^[A-Z][a-zA-Z0-9]*$/.test(name)) {
    check(String.snakeToPascal(String.pascalToSnake(name)) === name, `pascal, snake, pascal: ${name}`)
  }
  if (!name.includes("-")) {
    check(String.kebabToSnake(String.snakeToKebab(name)) === name, `snake, kebab, snake: ${name}`)
  }
  check(String.snakeToPascal(name) === String.capitalize(String.snakeToCamel(name)), `pascal and camel: ${name}`)
  forgetLastMatch()
}

const stripsMargins = () => {
  for (const separator of ["\n", "\r\n", "\r"]) {
    const text = ["  |a", "|", "b |c", "\t ||d", "", "   "].join(separator)
    check(String.stripMargin(text) === ["a", "", "b |c", "|d", "", "   "].join(separator), "stripMargin")
    check(String.stripMarginWith(text, "#") === text, "a line without the margin stays")
    check(Array.from(String.linesWithSeparators(text)).join("") === text, "linesWithSeparators keeps everything")
    check(Array.from(String.linesIterator(text)).join(separator) === text, "linesIterator leaves out the separators")
  }
  for (const input of [1, "a", null, undefined, {}, globalThis.Symbol("a")]) {
    check(Symbol.isSymbol(input) === (typeof input === "symbol"), "isSymbol")
    check(String.isString(input) === (typeof input === "string"), "isString")
    check(!RegExp.isRegExp(input), "isRegExp")
  }
  check(RegExp.isRegExp(/a/), "isRegExp")
  forgetLastMatch()
}

const cases: ReadonlyArray<() => void> = [
  stripsMargins,
  ...texts.flatMap((self) => [
    () => takesPieces(self),
    () => reads(self),
    ...texts.map((that) => () => findsAndSplits(self, that))
  ]),
  ...names.flatMap((name) => [() => convertsCase(name), () => convertsNames(name)])
]

let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
