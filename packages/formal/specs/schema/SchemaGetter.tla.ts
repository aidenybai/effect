// @heap 10000
// @mutant SchemaGetter.ts :: Option.map(self.transform(input), other.transform) => Option.map(input as any, other.transform as any) as any
// @mutant SchemaGetter.ts :: state.length = Math.max(state.length, token + 1) => state.length = token + 1
// @mutant SchemaGetter.ts :: const index = pair.indexOf(keyValueSeparator) => const index = pair.lastIndexOf(keyValueSeparator)
import * as Effect from "effect/Effect"
import * as Option from "effect/Option"
import * as SchemaGetter from "effect/SchemaGetter"
import * as SchemaIssue from "effect/SchemaIssue"
import * as SchemaTransformation from "effect/SchemaTransformation"
import { check } from "../../src/World.ts"

type Getter = SchemaGetter.Getter<any, any>
type Input = Option.Option<unknown>

const show = (value: unknown) => JSON.stringify(value)
const run = (getter: Getter, input: Input) => Effect.runSyncExit(SchemaGetter.run(getter, input, {}))
const describe = (exit: ReturnType<typeof run>) =>
  exit._tag === "Success" ? show(exit.value) : `fails with ${String(exit.cause)}`

const invalid = (input: unknown) => new SchemaIssue.InvalidValue({ expected: "less than 100" }, input)

/** Getters of every kind that a composition tells apart, on numbers. */
type Kind = "passthrough" | "transform" | "fill" | "drop" | "effect" | "async" | "default" | "required" | "check"
const getters: Record<Kind, () => Getter> = {
  passthrough: () => SchemaGetter.passthrough(),
  transform: () => SchemaGetter.transform((value: number) => value * 10),
  fill: () => SchemaGetter.transformOptional((input: Input) => Option.isNone(input) ? Option.some(7) : input),
  drop: () => SchemaGetter.transformOptional((input: Input) => Option.filter(input, (value) => value !== 10)),
  effect: () =>
    SchemaGetter.transformEffect((value: number) =>
      value < 100 ? Effect.succeed(value + 1) : Effect.fail(invalid(value))
    ),
  async: () => SchemaGetter.transformEffect((value: number) => Effect.map(Effect.succeed(value), (value) => -value)),
  default: () => SchemaGetter.withDefault(Effect.succeed(5)),
  required: () => SchemaGetter.required(),
  check: () => SchemaGetter.checkEffect((value: number) => Effect.succeed(value > 0 || "must be positive"))
}
const inputs: ReadonlyArray<Input> = [Option.none(), Option.some(1), Option.some(10), Option.some(undefined)]

/** What `Getters.tla` proves for all functions: a composition gives what the getters give one after the other. */
export const composeRunsInOrder = (first: Kind, second: Kind) => {
  const composed = SchemaGetter.compose(getters[first](), getters[second]())
  for (const input of inputs) {
    const middle = run(getters[first](), input)
    const expected = middle._tag === "Success" ? run(getters[second](), middle.value) : middle
    const actual = run(composed, input)
    check(
      describe(actual) === describe(expected),
      `${show(input)} gives ${describe(actual)}, not ${describe(expected)}`
    )
  }
}

/** Flipping a transformation swaps its two ways, and reverses a composition. */
export const flipReverses = (first: Kind, second: Kind) => {
  const s = new SchemaTransformation.Transformation(getters[first](), getters[second]())
  const t = new SchemaTransformation.Transformation(getters[second](), getters.transform())
  const composed = SchemaTransformation.composeTransformation(s, t)
  const flipped = SchemaTransformation.composeTransformation(t.flip(), s.flip())
  for (const input of inputs) {
    check(describe(run(composed.flip().decode, input)) === describe(run(flipped.decode, input)), "decode differs")
    check(describe(run(composed.flip().encode, input)) === describe(run(flipped.encode, input)), "encode differs")
    check(
      describe(run(composed.decode, input)) === describe(run(composed.flip().encode, input)),
      "flip changes a getter"
    )
  }
}

type Tree = "leaf" | "leaves" | "holes" | "object" | "proto" | "array" | "nested"
const trees: Record<Tree, unknown> = {
  leaf: "x",
  leaves: ["x", "", "y"],
  holes: { "21": "x" },
  object: { a: "x", "b c": ["x", "y"] },
  proto: { ["__proto__"]: "x", constructor: "y" },
  array: [{ a: "x" }, "y", ["z", "z"]],
  nested: [[{ a: ["1", "2"] }, "x"], [{ length: "3" }, "y"]]
}
type Key = "plain" | "index" | "empty" | "proto"
const keys: Record<Key, string> = { plain: "a", index: "0", empty: "", proto: "__proto__" }

/** A tree without a list of one or no items, or a key that is part of the notation, comes back from its entries. */
export const treesComeBack = (first: Tree, second: Tree, key: Key, inside: boolean) => {
  const record = Object.fromEntries([[keys[key], trees[first]], ["z", trees[second]]])
  // Inside a path, an empty key adds to a list, and an index next to other keys makes a list that they replace.
  if (inside && (key === "empty" || key === "index")) return
  // A path that starts with a bracket has no empty key before it.
  if (key === "empty" && first !== "leaf" && first !== "leaves") return
  const tree = inside ? { outer: record } : record
  const entries = SchemaGetter.collectBracketPathEntries((value) => typeof value === "string")(tree)
  const back = SchemaGetter.makeTreeRecord(entries)
  check(show(back) === show(tree), `${show(tree)} becomes ${show(entries)} and then ${show(back)}`)
}

type Path = "a" | "a[]" | "a[0]" | "a[1]" | "a[b]" | "a[0][b]" | "a[22]" | "" | "a["
/** Any entries make a tree of the values, where no path is lost but one that a later path replaces. */
export const entriesMakeATree = (a: Path, b: Path, c: Path) => {
  const tree: any = SchemaGetter.makeTreeRecord([[a, 1], [b, 2], [c, 3]])
  const values: Array<number> = []
  const visit = (value: any): void => {
    if (typeof value === "number") values.push(value)
    else if (value !== undefined) {
      check(!Array.isArray(value) || value.length - Object.keys(value).length <= 20, "a list has more than 20 holes")
      for (const key of Object.keys(value)) visit(value[key])
    }
  }
  visit(tree)
  check(values.includes(3), `the last entry is not in ${show(tree)}`)
  check(new Set(values).size === values.length, `a value is twice in ${show(tree)}`)
  // Paths that use "a" in one way don't replace each other.
  const use = (path: Path) =>
    path === "" || path === "a["
      ? "apart"
      : path.includes("[b]") && path !== "a[0][b]"
      ? "object"
      : path === "a"
      ? "leaf"
      : "list"
  const uses = new Set([a, b, c].map(use).filter((name) => name !== "apart"))
  const isNested = [a, b, c].some((path) => path === "a[0][b]")
  if (uses.size <= 1 && !isNested) check(values.length === 3, `a value is lost in ${show(tree)}`)
}

type Piece = "" | "a" | " b" | "=" | "c=d"
/** Keys and values without the separators come back, and only the first separator of a pair counts. */
export const pairsComeBack = (key: "a" | " b" | "__proto__", value: Piece, other: Piece, keepEmptyValues: boolean) => {
  for (const options of [{ keepEmptyValues }, { separator: "; ", keyValueSeparator: ": ", keepEmptyValues }]) {
    const record = Object.fromEntries([[key, value], ["z", other]])
    const { decode, encode } = SchemaTransformation.splitKeyValue(options)
    const text = run(encode, Option.some(record))
    if (text._tag === "Failure") throw new Error("joining fails")
    const expected = Object.fromEntries(Object.entries(record).filter(([, value]) => keepEmptyValues || value !== ""))
    const back = run(decode, text.value)
    check(describe(back) === show(Option.some(expected)), `${show(record)} comes back as ${describe(back)}`)
  }
}

export const listsComeBack = (a: Piece, b: Piece, separator: "," | ", ") => {
  const parts = run(SchemaGetter.split({ separator }), Option.some([a, b].join(separator)))
  check(describe(parts) === show(Option.some([a, b])), `the parts are ${describe(parts)}`)
  check(
    describe(run(SchemaGetter.split({ separator }), Option.some(""))) === show(Option.some([])),
    "an empty text has parts"
  )
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
