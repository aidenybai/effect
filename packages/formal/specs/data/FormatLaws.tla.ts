// @mutant Formatter.ts :: while (ancestors.length > 0 && ancestors[ancestors.length - 1] !== this) { => while (false) {
// @mutant Formatter.ts :: if (ancestors.includes(redacted)) { => if (ancestors.includes(redacted) || ancestors.length > 1) {
// @mutant Formatter.ts :: return undefined // circular reference => return "[Circular]"
// @mutant Formatter.ts :: ? "" : (typeof space === "number" => ? " " : (typeof space === "number"
// @mutant Formatter.ts :: return format(redacted) => return String(redacted)
// @mutant Formatter.ts :: ) ?? "null" => ) ?? ""
// @mutant Redacted.ts :: redactedRegistry.delete(self) => redactedRegistry.has(self)
// @mutant Inspectable.ts :: return input.map(toJson) => return input
import * as Equal from "effect/Equal"
import * as Equivalence from "effect/Equivalence"
import * as Formatter from "effect/Formatter"
import * as Hash from "effect/Hash"
import * as Inspectable from "effect/Inspectable"
import * as Redactable from "effect/Redactable"
import * as Redacted from "effect/Redacted"
import { check } from "../../src/World.ts"
import { forgetLastMatch } from "./Caches.ts"

const throws = (f: () => unknown): string => {
  try {
    f()
  } catch (error) {
    return error instanceof Error ? error.message : "not an error"
  }
  return "nothing"
}

const secret = "s3cr3t"

/** Hides its secret. */
const redactable: Redactable.Redactable & { readonly secret: string } = {
  secret,
  [Redactable.symbolRedactable]: () => "hidden"
}

// ---------------------------------------------------------------------------------------------------------------------
// The text of a value
// ---------------------------------------------------------------------------------------------------------------------

class Point {
  readonly x = 1
  readonly y = "a"
}

class Named {
  toString() {
    return "a name"
  }
}

const failing = {
  get a(): number {
    throw new Error("no")
  }
}

const isFormatted = () => {
  const examples: ReadonlyArray<readonly [unknown, string]> = [
    [null, "null"],
    [undefined, "undefined"],
    [1.5, "1.5"],
    [NaN, "NaN"],
    [true, "true"],
    [BigInt(5), "5n"],
    ["a\"\n", "\"a\\\"\\n\""],
    [[], "[]"],
    [[1, [BigInt(2), "3"]], "[1,[2n,\"3\"]]"],
    [{ a: 1, "b c": [null] }, "{\"a\":1,\"b c\":[null]}"],
    [new Set([1, "2"]), "Set([1,\"2\"])"],
    [new Map([["a", 1]]), "Map([[\"a\",1]])"],
    [new Date(0), "1970-01-01T00:00:00.000Z"],
    [new Date(NaN), "Invalid Date"],
    [/a/g, "/a/g"],
    [new Point(), "Point({\"x\":1,\"y\":\"a\"})"],
    [new Named(), "a name"],
    [new Error("a", { cause: new Error("b", { cause: 5 }) }), "Error: a (cause: Error: b (cause: 5))"],
    [redactable, "\"hidden\""],
    [failing, "{\"a\":\"[property access threw]\"}"]
  ]
  for (const [value, text] of examples) {
    check(Formatter.format(value) === text, `format gives ${text}`)
    // The value inside others, twice and next to itself
    check(Formatter.format([value, value]) === `[${text},${text}]`, `format of a list with ${text}`)
    check(Formatter.format({ value }) === `{"value":${text}}`, `format of an object with ${text}`)
    check(Formatter.format([value], { space: 2 }).startsWith("["), `format with space and ${text}`)
  }
  check(Formatter.format(new Named(), { ignoreToString: true }) === "Named({})", "ignoreToString")
  check(Formatter.format({ a: [1, 2], b: 3 }, { space: 1 }) === "{\n \"a\": [\n  1,\n  2\n ],\n \"b\": 3\n}", "space")
  check(Formatter.formatPath(["a", 1, "b\""]) === "[\"a\"][1][\"b\\\"\"]", "formatPath")
  forgetLastMatch()
}

type Json = null | boolean | number | string | ReadonlyArray<Json> | { readonly [key: string]: Json }

const jsons: ReadonlyArray<Json> = [
  null,
  true,
  0,
  -1.5,
  "",
  "a\"\\\n",
  [],
  {},
  [1, "2", [null]],
  { a: 1, b: { c: [], d: {} } },
  { "": 0, "a b": "c" }
]

const isJson = (json: Json) => {
  for (const space of [0, 2, "\t"]) {
    const text = Formatter.formatJson(json, { space })
    check(text === JSON.stringify(json, undefined, space), "formatJson of JSON is JSON.stringify")
    check(Equal.equals(JSON.parse(text), json), "and gives it back")
  }
  check(JSON.stringify(JSON.parse(Formatter.format(json))) === JSON.stringify(json), "format of JSON is JSON")
  check(Inspectable.toStringUnknown(json, 0) === (typeof json === "string" ? json : JSON.stringify(json)), "to string")
}

const extendsJson = () => {
  const examples: ReadonlyArray<readonly [unknown, unknown]> = [
    [BigInt(5), "5n"],
    [new Date(0), "1970-01-01T00:00:00.000Z"],
    [redactable, "hidden"],
    [new Error("a"), { name: "Error", message: "a" }],
    [Object.assign(new TypeError("a"), { code: 1 }), { code: 1, name: "TypeError", message: "a" }],
    [Redacted.make(secret), "<redacted>"],
    [NaN, null],
    [new Point(), { x: 1, y: "a" }]
  ]
  for (const [value, json] of examples) {
    check(Formatter.formatJson(value) === JSON.stringify(json), "formatJson")
    check(Formatter.formatJson([value, value]) === JSON.stringify([json, json]), "formatJson in a list")
    check(Formatter.formatJson({ value }) === JSON.stringify({ value: json }), "formatJson in an object")
    check(
      Formatter.formatJson({
        get value() {
          return value
        }
      }) === JSON.stringify({ value: json }),
      "in a getter"
    )
  }
  check(Formatter.formatJson(undefined) === "null", "formatJson of nothing")
  check(Formatter.formatJson({ a: undefined, b: 1 }) === "{\"b\":1}", "a property without a value")
}

// ---------------------------------------------------------------------------------------------------------------------
// Circular references: all graphs of three objects with two properties each
// ---------------------------------------------------------------------------------------------------------------------

type Edge = 0 | 1 | 2 | 3
interface Node {
  a?: unknown
  b?: unknown
}

/** What JSON.stringify gives for the unrolled graph, without what is inside itself. */
const unroll = (edges: ReadonlyArray<Edge>, node: number, around: ReadonlyArray<number>): string => {
  const parts: Array<string> = []
  for (const [i, name] of [[0, "a"], [1, "b"]] as const) {
    const to = edges[node * 2 + i]
    if (to === 3) parts.push(`"${name}":3`)
    else if (!around.includes(to)) parts.push(`"${name}":${unroll(edges, to, [...around, to])}`)
  }
  return `{${parts.join(",")}}`
}

const unrollCircular = (edges: ReadonlyArray<Edge>, node: number, around: ReadonlyArray<number>): string => {
  const [a, b] = [0, 1].map((i) => {
    const to = edges[node * 2 + i]
    if (to === 3) return "3"
    return around.includes(to) ? "[Circular]" : unrollCircular(edges, to, [...around, to])
  })
  return `{"a":${a},"b":${b}}`
}

const graph = (edges: ReadonlyArray<Edge>, hasGetters: boolean): Node => {
  const nodes: ReadonlyArray<Node> = [{}, {}, {}]
  const target = (edge: Edge) => edge === 3 ? 3 : nodes[edge]
  nodes.forEach((node, i) => {
    if (hasGetters && i > 0) {
      Object.defineProperty(node, "a", { enumerable: true, get: () => target(edges[i * 2]) })
    } else node.a = target(edges[i * 2])
    node.b = target(edges[i * 2 + 1])
  })
  return nodes[0]
}

const edge: ReadonlyArray<Edge> = [0, 1, 2, 3]
const isUnrolled = (first: Edge, second: Edge) => {
  for (const third of edge) {
    for (const fourth of edge) {
      for (const [fifth, sixth] of [[0, 1], [1, 2], [2, 3], [3, 0]] as const) {
        const edges = [first, second, third, fourth, fifth, sixth]
        const expected = unroll(edges, 0, [0])
        check(Formatter.formatJson(graph(edges, false)) === expected, `formatJson of the graph ${edges}`)
        check(Formatter.formatJson(graph(edges, true)) === expected, `formatJson of the graph with getters ${edges}`)
        check(Formatter.format(graph(edges, false)) === unrollCircular(edges, 0, [0]), `format of the graph ${edges}`)
      }
    }
  }
}

// ---------------------------------------------------------------------------------------------------------------------
// Secrets
// ---------------------------------------------------------------------------------------------------------------------

const isSecret = (label: string | undefined) => {
  const redacted = Redacted.make(secret, label === undefined ? undefined : { label })
  const same = Redacted.make(secret)
  const other = Redacted.make("other")
  check(Redacted.value(redacted) === secret && Redacted.isRedacted(redacted), "value gives the value back")
  check(!Redacted.isRedacted(secret) && !Redacted.isRedacted({ label }), "isRedacted")
  const shown = label === undefined ? "<redacted>" : `<redacted:${label}>`
  check(String(redacted) === shown && Formatter.format(redacted) === shown, "the text of a redacted value")
  check(JSON.stringify(redacted) === JSON.stringify(shown), "the JSON of a redacted value")
  const error = new Error("e", { cause: redacted })
  check(Formatter.format(error) === `Error: e (cause: ${shown})`, "the text of an error with a redacted cause")
  for (const holder of [redacted, [redacted], { redacted }, new Map([[1, redacted]])]) {
    const texts = [
      Formatter.format(holder),
      Formatter.format(holder, { ignoreToString: true, space: 2 }),
      Formatter.formatJson(holder),
      Inspectable.toStringUnknown(holder),
      JSON.stringify(Inspectable.toJson(holder))
    ]
    check(!texts.some((text) => text.includes(secret)), "no text shows the secret")
  }
  check(Equal.equals(redacted, same) && Hash.hash(redacted) === Hash.hash(same), "Equal is on the values")
  check(!Equal.equals(redacted, other), "other values aren't equal")
  const equivalence = Redacted.makeEquivalence(Equivalence.strictEqual<string>())
  check(equivalence(redacted, same) && !equivalence(redacted, other), "makeEquivalence")

  check(Redacted.wipeUnsafe(redacted), "wipeUnsafe finds the value")
  check(throws(() => Redacted.value(redacted)).startsWith("Unable to get redacted value"), "no value is left")
  check(!Redacted.wipeUnsafe(redacted), "nothing is left to wipe")
  check(Redacted.value(same) === secret && String(redacted) === shown, "the others stay")
}

const isRedacted = () => {
  for (const value of [1, "a", null, undefined, {}, [redactable]]) {
    check(Redactable.redact(value) === value && !Redactable.isRedactable(value), "redact keeps all others")
  }
  check(Redactable.isRedactable(redactable) && Redactable.redact(redactable) === "hidden", "redact")
  for (
    const holder of [redactable, [redactable], { redactable }, {
      get a() {
        return redactable
      }
    }]
  ) {
    check(!Formatter.format(holder).includes(secret), "format redacts")
    check(!Formatter.formatJson(holder).includes(secret), "formatJson redacts")
    check(!Inspectable.toStringUnknown(holder).includes(secret), "toStringUnknown redacts")
  }
  check(Inspectable.toJson(redactable) === "hidden", "toJson redacts")
  check(JSON.stringify(Inspectable.toJson([redactable, [redactable]])) === "[\"hidden\",[\"hidden\"]]", "and in lists")
}

const isInspected = () => {
  const plain = { a: BigInt(1) }
  check(Inspectable.toJson(plain) === plain, "toJson keeps plain objects")
  check(Inspectable.toJson({ toJSON: () => 1 }) === 1, "toJson calls toJSON")
  check(
    Inspectable.toJson({
      toJSON: () => {
        throw new Error()
      }
    }) === "[toJSON threw]",
    "toJson never throws"
  )
  check(Inspectable.toStringUnknown("a") === "a", "a string stays")
  check(Inspectable.toStringUnknown(BigInt(1)) === "1n", "a bigint")

  class Value extends Inspectable.Class {
    toJSON() {
      return { value: 1 }
    }
  }
  const value = new Value()
  check(String(value) === Formatter.format(value.toJSON()), "the text of an inspectable value is the one of its JSON")
  check(JSON.stringify(value[Inspectable.NodeInspectSymbol]()) === "{\"value\":1}", "what node shows")
}

const cases: ReadonlyArray<() => void> = [
  isFormatted,
  ...jsons.map((json) => () => isJson(json)),
  extendsJson,
  ...edge.flatMap((first) => edge.map((second) => () => isUnrolled(first, second))),
  () => isSecret(undefined),
  () => isSecret("KEY"),
  isRedacted,
  isInspected
]

let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
