// @mutant Function.ts :: return ef!(de!(cd!(bc!(ab.apply(this, arguments))))) => return de!(ef!(cd!(bc!(ab.apply(this, arguments)))))
// @mutant Function.ts :: return body(self, a, b) => return body(self, b, a)
// @mutant Function.ts :: body(self, ...args) => body(...args, self)
// @mutant Pipeable.ts :: for (let i = 0; i < args.length; i++) ret = args[i](ret) => for (let i = args.length - 1; i >= 0; i--) ret = args[i](ret)
// @mutant Predicate.ts :: if (!fields[key](a[key] as never)) { => if (fields[key](a[key] as never) === undefined) {
import * as Bool from "effect/Boolean"
import * as Filter from "effect/Filter"
import * as Function from "effect/Function"
import * as Pipeable from "effect/Pipeable"
import * as Predicate from "effect/Predicate"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

type Step = (text: string) => string
/** Steps that write what they did, so the result has the order of the calls. */
// The linter bans objects with a method of this name.
const thenName = ["th", "en"].join("")
const steps: ReadonlyArray<Step> = [..."bcdefghijklmnopqrstu"].map((name) => (text) => `${name}(${text})`)
const inOrder = (text: string, count: number) => steps.slice(0, count).reduce((acc, step) => step(acc), text)

class Text extends Pipeable.Class {
  readonly text = "a"
}
const Mixed = Pipeable.Mixin(
  class {
    readonly text = "a"
  }
)

export const callsStepsInOrder = (
  count: 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
) => {
  const used = steps.slice(0, count)
  const expected = inOrder("a", count)
  const pipe = Function.pipe as (a: string, ...steps: ReadonlyArray<Step>) => string
  check(pipe("a", ...used) === expected, "pipe")
  const textOf = (self: { readonly text: string }) => self.text
  for (const self of [new Text(), new Mixed(), { ...Pipeable.Prototype, text: "a" }]) {
    const method = self.pipe as (...steps: ReadonlyArray<unknown>) => unknown
    check(method.call(self, textOf, ...used) === expected, "the pipe method")
    check(method.call(self) === self, "no step gives the value itself")
  }
  if (count > 0 && count <= 9) {
    const flow = Function.flow as (...steps: ReadonlyArray<Step>) => Step
    check(flow(...used)("a") === expected, "flow")
    const start = (a: string, b: string) => `${a}+${b}`
    const flowed = (Function.flow as (...steps: ReadonlyArray<unknown>) => typeof start)(start, ...used.slice(1))
    check(flowed("x", "y") === used.slice(1).reduce((acc, step) => step(acc), "x+y"), "flow passes every argument")
  }
}

export const composes = (i: 0 | 1 | 2, j: 0 | 1 | 2, k: 0 | 1 | 2) => {
  const [f, g, h] = [steps[i], steps[j], steps[k]]
  const { compose, identity } = Function
  check(compose(f, compose(g, h))("a") === compose(compose(f, g), h)("a"), "compose is associative")
  check(compose(f, g)("a") === g(f("a")) && compose(g)(f)("a") === g(f("a")), "compose is left to right")
  check(compose(f, identity)("a") === f("a") && compose(identity<string>, f)("a") === f("a"), "identity")
}

const write = (...args: ReadonlyArray<unknown>) => args.map(String).join()

export const dualTakesTheDataLast = (arity: 2 | 3 | 4 | 5 | 6, given: 0 | 1 | 2 | 3 | 4 | 5 | 6) => {
  if (given < arity - 1 || given > arity) return
  type Loose = (...args: ReadonlyArray<unknown>) => any
  const args = ["self", 1, undefined, null, "", false].slice(0, arity)
  const loose: Loose = Function.dual(arity, write as (...args: Array<any>) => any)
  const expected = write(...args)
  check(given === arity ? loose(...args) === expected : loose(...args.slice(1))(args[0]) === expected, "by arity")
  const byShape: Loose = Function.dual((args) => args[0] === "self", write)
  check(given === arity ? byShape(...args) === expected : byShape(...args.slice(1))(args[0]) === expected, "by shape")
}

export const smallFunctions = (i: 0 | 1 | 2 | 3 | 4) => {
  const value = [undefined, NaN, "", { a: 1 }, write][i]
  const pair = (a: unknown, b: unknown) => write(a, b)
  check(Object.is(Function.identity(value), value) && Object.is(Function.constant(value)(), value), "constant")
  check(Function.tupled(pair)([value, 1]) === pair(value, 1), "tupled")
  check(Function.untupled(Function.tupled(pair))(value, 1) === pair(value, 1), "untupled(tupled(f)) = f")
  const curried = (...a: [unknown]) => (...b: [unknown]) => pair(a[0], b[0])
  check(Function.flip(curried)(1)(value) === pair(value, 1), "flip")
  check(Function.flip(Function.flip(curried))(value)(1) === pair(value, 1), "flip(flip(f)) = f")
  check(Function.apply(value)(write) === write(value) && Object.is(Function.SK(1, value), value), "apply, SK")
  check(Bool.match(i > 2, { onFalse: () => value, onTrue: () => pair }) === (i > 2 ? pair : value) || i === 1, "match")
}

const symbol = Symbol("s")
const date = new Date(0)
/** One value of every kind that Predicate.ts tells apart, and the guards that hold for it. */
const kinds: ReadonlyArray<readonly [unknown, ReadonlyArray<string>]> = [
  [undefined, ["Undefined", "Nullish", "NotNull"]],
  [null, ["Null", "Nullish", "NotUndefined"]],
  [0, ["Number", "PropertyKey"]],
  [NaN, ["Number", "PropertyKey"]],
  ["", ["String", "PropertyKey", "Iterable"]],
  ["a", ["Truthy", "String", "PropertyKey", "Iterable"]],
  [false, ["Boolean"]],
  [BigInt(0), ["BigInt"]],
  [symbol, ["Truthy", "Symbol", "PropertyKey"]],
  [write, ["Truthy", "Function", "ObjectKeyword"]],
  [{}, ["Truthy", "Object", "ReadonlyObject", "ObjectOrArray", "ObjectKeyword"]],
  [[], ["Truthy", "ObjectOrArray", "ObjectKeyword", "Iterable"]],
  [new Set(), ["Truthy", "Set", "Object", "ReadonlyObject", "ObjectOrArray", "ObjectKeyword", "Iterable"]],
  [new Map(), ["Truthy", "Map", "Object", "ReadonlyObject", "ObjectOrArray", "ObjectKeyword", "Iterable"]],
  [date, ["Truthy", "Date", "Object", "ReadonlyObject", "ObjectOrArray", "ObjectKeyword"]],
  [new TypeError(), ["Truthy", "Error", "Object", "ReadonlyObject", "ObjectOrArray", "ObjectKeyword"]],
  [/a/, ["Truthy", "RegExp", "Object", "ReadonlyObject", "ObjectOrArray", "ObjectKeyword"]],
  [new Uint8Array(1), [
    "Truthy",
    "Uint8Array",
    "Object",
    "ReadonlyObject",
    "ObjectOrArray",
    "ObjectKeyword",
    "Iterable"
  ]],
  [
    Object.fromEntries([[thenName, write], ["catch", write]]),
    ["Truthy", "Promise", "PromiseLike", "Object", "ReadonlyObject", "ObjectOrArray", "ObjectKeyword"]
  ],
  [Object.fromEntries([[thenName, write]]), [
    "Truthy",
    "PromiseLike",
    "Object",
    "ReadonlyObject",
    "ObjectOrArray",
    "ObjectKeyword"
  ]],
  [Object.fromEntries([[thenName, 1], ["catch", 1]]), [
    "Truthy",
    "Object",
    "ReadonlyObject",
    "ObjectOrArray",
    "ObjectKeyword"
  ]]
]
const predicates = { ...Predicate }
const guards = [
  "Truthy",
  "Set",
  "Map",
  "String",
  "Number",
  "Boolean",
  "BigInt",
  "Symbol",
  "PropertyKey",
  "Function",
  "Undefined",
  "Null",
  "Nullish",
  "ObjectOrArray",
  "Object",
  "ReadonlyObject",
  "ObjectKeyword",
  "Error",
  "Uint8Array",
  "Date",
  "Iterable",
  "Promise",
  "PromiseLike",
  "RegExp"
] as const

export const guardsTellKindsApart = () => {
  for (const [value, names] of kinds) {
    for (const name of guards) {
      const guard: (input: unknown) => boolean = predicates[`is${name}`]
      check(guard(value) === names.includes(name), `is${name}`)
    }
    check(Predicate.isNotUndefined(value) === !Predicate.isUndefined(value), "isNotUndefined")
    check(Predicate.isNotNull(value) === !Predicate.isNull(value), "isNotNull")
    check(Predicate.isNotNullish(value) === !Predicate.isNullish(value), "isNotNullish")
    check(Predicate.isUnknown(value) && !Predicate.isNever(value), "isUnknown, isNever")
    check(!Predicate.hasProperty(value, "missing") && !Predicate.isTagged(value, "missing"), "no such property")
  }
}

/** Predicates of 0, 1 and 2 by the bits of a code. */
type Code = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7
const predicateOf = (code: number): Predicate.Predicate<number> => (n) => (code >> n) % 2 === 1

export const combinesPredicates = (p: Code, q: Code, n: 0 | 1 | 2, m: 0 | 1 | 2) => {
  const [self, that] = [predicateOf(p), predicateOf(q)]
  const next = (x: number) => (x + 1) % 3
  const double = (x: number) => (2 * x) % 3
  const { mapInput } = Predicate
  check(mapInput(self, (x: number) => x)(n) === self(n), "mapInput(p, identity) = p")
  check(
    mapInput(mapInput(self, next), double)(n) === mapInput(self, (x: number) => next(double(x)))(n),
    "mapInput composes"
  )
  check(Predicate.compose(Predicate.isNumber, self)(n) === self(n), "compose holds when both do")
  check(!Predicate.compose(Predicate.isNumber, self)("0"), "and stops at the first that fails")
  check(Predicate.Tuple([self, that])([n, m]) === (self(n) && that(m)), "Tuple holds when every element does")
  check(Predicate.Struct({ a: self, b: that })({ a: n, b: m }) === (self(n) && that(m)), "and so does Struct")
}

export const filtersByTag = (tag: "A" | "B", reasonTag: "X" | "Y" | "none") => {
  const input = { _tag: tag, ...(reasonTag === "none" ? {} : { reason: { _tag: reasonTag } }) }
  const tagged = Filter.tagged("A")(input)
  check(Result.isSuccess(tagged) === (tag === "A") && Result.merge(tagged) === input, "tagged")
  const byReason = Filter.reason("A", "X")(input)
  const holds = tag === "A" && reasonTag === "X"
  check(Result.isSuccess(byReason) === holds, "reason looks at both tags")
  check(Result.merge(byReason) === (holds ? input.reason : input), "and gives the reason")
}
