// @heap 10000
// @mutant SchemaIssue.ts :: [...path, ...issue.path] => [...issue.path, ...path]
// @mutant SchemaIssue.ts :: messageOverride ?? getFilterMessage(issue, checkHook) => getFilterMessage(issue, checkHook) ?? messageOverride
// @mutant SchemaIssue.ts :: messageOverride ?? leafHook(issue) => leafHook(issue)
import * as Result from "effect/Result"
import * as Schema from "effect/Schema"
import * as SchemaIssue from "effect/SchemaIssue"
import { check } from "../../src/World.ts"

type Line = { readonly path: ReadonlyArray<PropertyKey>; readonly message: string }
type Tree = { readonly issue: SchemaIssue.Issue; readonly lines: ReadonlyArray<Line> }

const show = (lines: ReadonlyArray<Line>) => JSON.stringify(lines.map((line) => [line.path, line.message]))
const standard = SchemaIssue.makeFormatterStandardSchemaV1()
const text = SchemaIssue.makeFormatterDefault()
const linesOf = (issue: SchemaIssue.Issue): ReadonlyArray<Line> =>
  standard(issue).issues.map((line) => ({ path: line.path as ReadonlyArray<PropertyKey>, message: line.message }))

type Leaf = "missing" | "unexpected" | "type" | "value" | "expected" | "forbidden" | "noMember" | "message"
type Node = "filter" | "named" | "filterMessage" | "encoding" | "pointer" | "longPointer" | "composite" | "anyOf"

const ast = Schema.String.ast
const union = Schema.Union([Schema.String, Schema.Finite]).ast as any
const leaf = (kind: Leaf): Tree => {
  const one = (issue: SchemaIssue.Issue, message: string): Tree => ({ issue, lines: [{ path: [], message }] })
  switch (kind) {
    case "missing":
      return one(new SchemaIssue.MissingKey(undefined), "Missing key")
    case "unexpected":
      return one(new SchemaIssue.UnexpectedKey(ast, 1, {}), "Expected no excess property")
    case "type":
      return one(new SchemaIssue.InvalidType(ast, 1, { reportInput: true }), "Expected string, got 1")
    case "value":
      return one(new SchemaIssue.InvalidValue(undefined, "a", { reportInput: true }), `Invalid data "a"`)
    case "expected":
      return one(new SchemaIssue.InvalidValue({ expected: "a day" }, "a", {}), "Expected a day")
    case "forbidden":
      return one(new SchemaIssue.Forbidden(undefined), "Forbidden operation")
    case "noMember":
      return one(new SchemaIssue.AnyOf(union, [], 1, {}), "Expected string | number")
    case "message":
      return one(new SchemaIssue.InvalidValue({ message: "own" }), "own")
  }
}

const override = (tree: Tree, message: string): ReadonlyArray<Line> => tree.lines.map(({ path }) => ({ path, message }))
const plain = Schema.makeFilter(() => false)
const named = Schema.makeFilter(() => false, { expected: "a name" })
const wrap = (kind: Node, tree: Tree): Tree => {
  const { issue, lines } = tree
  const at = (...keys: ReadonlyArray<PropertyKey>) => lines.map((line) => ({ ...line, path: [...keys, ...line.path] }))
  // The message of a filter: its own, that of the issue in it, or for an invalid value what it expects.
  const filtered = (expected: string) => {
    if (issue._tag !== "InvalidValue") return lines
    if (issue.annotations?.message !== undefined) return lines
    return override(tree, `Expected ${issue.annotations?.expected ?? expected}`)
  }
  switch (kind) {
    case "filter":
      return { issue: new SchemaIssue.Filter(plain as any, issue), lines: filtered("<filter>") }
    case "named":
      return { issue: new SchemaIssue.Filter(named as any, issue), lines: filtered("a name") }
    case "filterMessage": {
      const filter = Schema.makeFilter(() => false, { message: "of the filter" })
      return { issue: new SchemaIssue.Filter(filter as any, issue), lines: override(tree, "of the filter") }
    }
    case "encoding":
      return { issue: new SchemaIssue.Encoding(ast, issue), lines }
    case "pointer":
      return { issue: new SchemaIssue.Pointer(["a"], issue), lines: at("a") }
    case "longPointer":
      return { issue: new SchemaIssue.Pointer(["b", 0], issue), lines: at("b", 0) }
    case "composite": {
      const other = new SchemaIssue.Pointer(["z"], new SchemaIssue.MissingKey(undefined))
      return {
        issue: new SchemaIssue.Composite(ast, [issue, other]),
        lines: [...lines, { path: ["z"], message: "Missing key" }]
      }
    }
    case "anyOf":
      return { issue: new SchemaIssue.AnyOf(union, [issue]), lines }
  }
}

/** The lines are those of the leaves in order, with the keys on the way and the message nearest to the root. */
export const linesAreTheLeaves = (outer: Node, middle: Node, inner: Leaf) => {
  const { issue, lines } = wrap(outer, wrap(middle, leaf(inner)))
  check(show(linesOf(issue)) === show(lines), `${show(linesOf(issue))} instead of ${show(lines)}`)
  const expected = lines.map((line) =>
    line.path.length === 0
      ? line.message
      : `${line.message}\n  at ${line.path.map((key) => `[${JSON.stringify(key)}]`).join("")}`
  )
  check(text(issue) === expected.join("\n"), `the text is ${text(issue)}`)
}

const schema = Schema.Struct({
  a: Schema.String,
  b: Schema.optionalKey(Schema.Array(Schema.Finite.check(Schema.isGreaterThan(0)))),
  c: Schema.Struct({ d: Schema.FiniteFromString })
})
type Field = "good" | "wrong" | "deep" | "missing"
const inputs = {
  a: { good: "x", wrong: 7, deep: null },
  b: { good: [1, 2], wrong: 7, deep: [1, -7, "secret"] },
  c: { good: { d: "1" }, wrong: 7, deep: { d: "secret" } }
}
const inputOf = (a: Field, b: Field, c: Field) => {
  const input: Record<string, unknown> = {}
  if (a !== "missing") input.a = inputs.a[a]
  if (b !== "missing") input.b = inputs.b[b]
  if (c !== "missing") input.c = inputs.c[c]
  return input
}
const decode = Schema.decodeUnknownResult(schema)
const failureOf = (input: unknown, options: { errors: "first" | "all"; reportInput: boolean }) => {
  const result = decode(input, options)
  return Result.isFailure(result) ? linesOf(result.failure.issue) : []
}

/** `errors: "all"` reports every wrong part once, at its path, and `"first"` only the first of them. */
export const everyMistakeHasItsPath = (a: Field, b: Field, c: Field) => {
  const paths: Array<string> = []
  if (a !== "good") paths.push(`["a"]`)
  if (b === "wrong") paths.push(`["b"]`)
  if (b === "deep") paths.push(`["b",1]`, `["b",2]`)
  if (c === "wrong" || c === "missing") paths.push(`["c"]`)
  if (c === "deep") paths.push(`["c","d"]`)
  const all = failureOf(inputOf(a, b, c), { errors: "all", reportInput: false })
  const found = all.map((line) => JSON.stringify(line.path))
  check(found.join() === paths.join(), `${found} instead of ${paths}`)
  const first = failureOf(inputOf(a, b, c), { errors: "first", reportInput: false })
  check(show(first) === show(all.slice(0, 1)), `the first of ${show(all)} is ${show(first)}`)
}

/** Messages quote the input only when `reportInput` asks for it, and it changes nothing else. */
export const inputsStayPrivate = (a: Field, b: Field, c: Field) => {
  const input = inputOf(a, b, c)
  const hidden = failureOf(input, { errors: "all", reportInput: false })
  check(!/7|secret|null/.test(show(hidden)), `the input is in ${show(hidden)}`)
  const reported = failureOf(input, { errors: "all", reportInput: true })
  check(reported.length === hidden.length, `${reported.length} lines instead of ${hidden.length}`)
  reported.forEach((line, index) => {
    check(show([{ ...line, message: "" }]) === show([{ ...hidden[index], message: "" }]), "the path differs")
    // Text that is no number is reported as the number it was read as.
    check(line.message === "Missing key" || /7|secret|null|NaN/.test(line.message), `no input in ${line.message}`)
  })
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
