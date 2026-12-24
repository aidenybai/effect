// @mutant internal/matcher.ts :: if (!(key in u) || predicate((u as any)[key]) === false) { => if (predicate((u as any)[key]) === false) {
// @mutant internal/matcher.ts :: if (!Array.isArray(u) || u.length < len) { => if (!Array.isArray(u)) {
// @mutant internal/matcher.ts :: _[field].startsWith(pattern) => _[field].endsWith(pattern)
// @mutant internal/matcher.ts :: forwardArgs ? (f as any)(a.failure, ...args) => forwardArgs ? (f as any)(a.failure)
// @mutant internal/matcher.ts :: return f(cached.pass, ...args as Args) => return f(cached.input as any, ...args as Args)
// @mutant internal/matcher.ts :: guarded = { input, pass: result.success } => guarded = undefined
import * as Match from "effect/Match"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

const symbol = Symbol.for("formal/data/key")

/** A matcher with one case, as a predicate. */
const accepts = (pattern: unknown, input: unknown): boolean =>
  Match.type<any>().pipe(Match.when(pattern as any, () => true), Match.orElse(() => false))(input) as boolean

// ---------------------------------------------------------------------------------------------------------------------
// Patterns
// ---------------------------------------------------------------------------------------------------------------------

const primitives = [0, 1, "", "a", true, false, null, undefined, BigInt(1), symbol]
const others: ReadonlyArray<unknown> = [{}, [], { a: 1 }, [1], Object.create(null)]

const patterns = () => {
  for (const pattern of primitives) {
    for (const input of [...primitives, ...others]) {
      const isSame = pattern === input
      check(accepts(pattern, input) === isSame, "a primitive matches itself")
      check(accepts({ a: pattern }, { a: input, b: 1 }) === isSame, "in a property")
      check(accepts([pattern], [input, 1]) === isSame, "in an element")
      check(accepts([1, { a: [pattern] }], [1, { a: [input] }]) === isSame, "deep inside")
      const accepted = Match.type<any>().pipe(Match.not(pattern as any, () => false), Match.orElse(() => true))(input)
      check(accepted === isSame, "not is the opposite")
    }
  }
  check(accepts({ a: undefined }, { a: undefined }), "a property that is there")
  check(!accepts({ a: undefined }, {}), "a property that isn't there")
  check(accepts({ [symbol]: 1 }, { [symbol]: 1 }) && !accepts({ [symbol]: 1 }, { [symbol]: 2 }), "a symbol")
  check(!accepts([undefined], []), "an element that isn't there")
  check(accepts({}, []) && accepts({}, {}) && !accepts({}, null) && !accepts({}, "a"), "an empty pattern is any object")
  check(
    accepts({ a: (n: number) => n > 1 }, { a: 2 }) && !accepts({ a: (n: number) => n > 1 }, { a: 1 }),
    "a predicate"
  )
}

const isIn = (n: number) => (m: unknown) => typeof m === "number" && m % n === 0

const combinations = (n: number) => {
  const two = isIn(2)
  const three = isIn(3)
  const or = Match.type<number>().pipe(Match.whenOr(two, three, () => true), Match.orElse(() => false))
  const and = Match.type<number>().pipe(Match.whenAnd(two, three, () => true), Match.orElse(() => false))
  check(or(n) === (two(n) || three(n)), "whenOr")
  check(and(n) === (two(n) && three(n)), "whenAnd")
  const literals = Match.type<number>().pipe(Match.whenOr(1, 2, 3, () => true), Match.orElse(() => false))
  const is = Match.type<number>().pipe(Match.when(Match.is(1, 2, 3), () => true), Match.orElse(() => false))
  check(literals(n) === is(n) && is(n) === (n >= 1 && n <= 3), "whenOr of literals is Match.is")
}

const refinements = () => {
  const examples: ReadonlyArray<readonly [any, (u: unknown) => boolean]> = [
    [Match.string, (u) => typeof u === "string"],
    [Match.number, (u) => typeof u === "number"],
    [Match.boolean, (u) => typeof u === "boolean"],
    [Match.bigint, (u) => typeof u === "bigint"],
    [Match.symbol, (u) => typeof u === "symbol"],
    [Match.undefined, (u) => u === undefined],
    [Match.null, (u) => u === null],
    [Match.defined, (u) => u !== undefined && u !== null],
    [Match.any, () => true],
    [Match.nonEmptyString, (u) => typeof u === "string" && u !== ""],
    [Match.record, (u) => typeof u === "object" && u !== null && !Array.isArray(u)],
    [Match.date, (u) => u instanceof Date],
    [Match.instanceOf(Date), (u) => u instanceof Date],
    [Match.instanceOfUnsafe(Array), (u) => Array.isArray(u)]
  ]
  for (const [refinement, expected] of examples) {
    for (const input of [...primitives, ...others, new Date(0)]) {
      check(refinement(input) === expected(input) && accepts(refinement, input) === expected(input), "a refinement")
    }
  }
}

// ---------------------------------------------------------------------------------------------------------------------
// Tags and literals
// ---------------------------------------------------------------------------------------------------------------------

type Shape =
  | { readonly _tag: "Circle"; readonly radius: number }
  | { readonly _tag: "Square"; readonly side: number }
  | { readonly _tag: "Square.Unit" }
const shapes: ReadonlyArray<Shape> = [
  { _tag: "Circle", radius: 1 },
  { _tag: "Square", side: 2 },
  { _tag: "Square.Unit" }
]

const handlers = {
  Circle: (circle: { readonly radius: number }) => circle.radius,
  Square: (square: { readonly side: number }) => square.side,
  "Square.Unit": () => 7
}

const tags = () => {
  const byTag = Match.type<Shape>().pipe(
    Match.tag("Circle", (circle) => circle.radius),
    Match.tag("Square", (square) => square.side),
    Match.tag("Square.Unit", () => 7),
    Match.exhaustive
  )
  const all = [
    byTag,
    Match.type<Shape>().pipe(Match.tagsExhaustive(handlers)),
    Match.type<Shape>().pipe(Match.tags(handlers), Match.exhaustive),
    Match.type<Shape>().pipe(Match.discriminatorsExhaustive("_tag")(handlers)),
    Match.typeTags<Shape>()(handlers),
    Match.valueTags(handlers) as (shape: Shape) => number,
    (shape: Shape) => Match.valueTags(shape, handlers),
    (shape: Shape) => Match.value(shape).pipe(Match.tagsExhaustive(handlers))
  ]
  shapes.forEach((shape, i) => {
    for (const match of all) check(match(shape) === [1, 2, 7][i], "all ways to match on tags agree")
    const starts = Match.type<Shape>().pipe(Match.tagStartsWith("Square", (s) => s._tag), Match.orElse(() => "none"))
    check(starts(shape) === (shape._tag === "Circle" ? "none" : shape._tag), "tagStartsWith")
    const two = Match.type<Shape>().pipe(Match.tag("Circle", "Square.Unit", (s) => s._tag), Match.orElse(() => "none"))
    check(two(shape) === (shape._tag === "Square" ? "none" : shape._tag), "tag with two tags")
    const some = Match.type<Shape>().pipe(Match.tags({ Circle: () => 1 }), Match.option)
    check(Option.isSome(some(shape)) === (shape._tag === "Circle"), "tags with a part of them")
  })
  // Only own properties of the handlers are cases
  const untyped = Match.type<any>().pipe(Match.tags({ Circle: () => 1 } as any), Match.orElse(() => 0))
  for (const input of [null, undefined, 1, {}, { _tag: "toString" }, { _tag: "constructor" }, { _tag: 1 }]) {
    check(untyped(input) === 0, "no case")
  }
  const literal = Match.type<"a" | "b" | 1>().pipe(Match.literalsExhaustive({ a: () => 1, b: () => 2, 1: () => 3 }))
  check(literal("a") === 1 && literal("b") === 2 && literal(1) === 3, "literalsExhaustive")
  const part = Match.type<any>().pipe(Match.literals({ a: () => 1 } as any), Match.orElse(() => 0))
  check(part("a") === 1 && part("toString") === 0 && part(["a"]) === 0 && part(null) === 0, "literals")
}

// ---------------------------------------------------------------------------------------------------------------------
// Handlers
// ---------------------------------------------------------------------------------------------------------------------

const calls = () => {
  // The filter runs once for each match, and the handler gets what it passes
  let runs = 0
  const half = (n: number) => {
    runs++
    return n % 2 === 0 ? Result.succeed(n / 2) : Result.fail("odd")
  }
  const match = Match.type<number>().pipe(Match.whenFilter(half, (n) => `half ${n}`), Match.orElse((n) => `odd ${n}`))
  check(match(4) === "half 2" && runs === 1, "whenFilter gives the passed value")
  check(match(3) === "odd 3" && runs === 2, "or goes on with the input")
  check(match(6) === "half 3" && runs === 3, "again")
  const value = Match.value(8).pipe(Match.whenFilter(half, (n) => n), Match.orElse(() => 0))
  check(value === 4 && runs === 4, "also for a value")
  // A match inside a match with the same case
  const halve: (n: number) => number = Match.type<number>().pipe(
    Match.whenFilter(half, (n): number => n === 0 ? 0 : halve(n) + 1),
    Match.orElse(() => 0)
  )
  check(halve(24) === 3, "the inner match doesn't disturb the outer one")

  const add = Match.fn((a: number, _b: number) => a).pipe(
    Match.when(1, (a, first, second) => a + first + second * 10),
    Match.orElse((a, first, second) => -(a + first + second * 10))
  )
  check(add(1, 2) === 22 && add(2, 3) === -34, "fn gives the arguments to the handlers")
  const more = Match.fn((a: number, _b: number) => a).pipe(
    Match.when(1, (a, _, b) => a + b),
    Match.when(2, (a, _, b) => a * b),
    Match.option
  )
  check(Option.getOrThrow(more(1, 5)) === 6 && Option.getOrThrow(more(2, 5)) === 10, "with two cases")
  check(Option.isNone(more(3, 5)), "and without one")

  const absurd = Match.type<number>().pipe(Match.when(1, () => "one"), Match.orElseAbsurd)
  check(absurd(1) === "one", "orElseAbsurd")
  let hasThrown = false
  try {
    absurd(2)
  } catch {
    hasThrown = true
  }
  check(hasThrown, "orElseAbsurd throws without a case")

  // A matcher is a value: adding a case makes another one
  const base = Match.type<number>().pipe(Match.when(1, () => "one"))
  const extended = base.pipe(Match.when(2, () => "two"))
  check(base.pipe(Match.orElse(() => "none"))(2) === "none", "the first stays")
  check(extended.pipe(Match.orElse(() => "none"))(2) === "two", "the second has both")
  const typed = Match.type<number>().pipe(Match.withReturnType<string>(), Match.when(1, () => "one"), Match.option)
  check(Option.getOrThrow(typed(1)) === "one", "withReturnType changes nothing")
}

const cases: ReadonlyArray<() => void> = [
  patterns,
  ...[0, 1, 2, 3, 4, 6].map((n) => () => combinations(n)),
  refinements,
  tags,
  calls
]

let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
