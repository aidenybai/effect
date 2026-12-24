// @mutant Filter.ts :: if (Result.isFailure(rightOut)) return Result.fail(input) => if (Result.isFailure(rightOut)) return Result.fail(leftOut.success) as any
// @mutant Filter.ts :: return Result.isSuccess(selfResult) ? selfResult as Result.Result<Pass1> : that(input) => return Result.isFailure(selfResult) ? selfResult as any : that(input)
// @mutant Option.ts :: isNone(self) ? map(that(), result.succeed) : map(self, result.fail) => isNone(self) ? map(that(), result.fail) : map(self, result.succeed)
// @mutant Option.ts :: [none(), some(e.failure)] : [some(e.success), none()] => [some(e.failure), none()] : [none(), some(e.success)]
// @mutant internal/effect.ts :: self._tag === "Success" ? Result.succeed(self.value) : Result.fail(self as any) => self._tag === "Success" ? Result.succeed(self.value) : Result.fail((self as any).cause)
import * as BigDecimal from "effect/BigDecimal"
import * as Cause from "effect/Cause"
import * as Combiner from "effect/Combiner"
import * as Equal from "effect/Equal"
import * as Equivalence from "effect/Equivalence"
import * as Exit from "effect/Exit"
import * as Filter from "effect/Filter"
import * as Function from "effect/Function"
import * as Number from "effect/Number"
import * as Option from "effect/Option"
import * as Order from "effect/Order"
import * as Rational from "effect/Rational"
import * as Result from "effect/Result"
import * as Struct from "effect/Struct"
import * as Tuple from "effect/Tuple"
import { check } from "../../src/World.ts"

const same = (self: unknown, that: unknown, message: string) => check(Equal.equals(self, that), message)

const throws = (f: () => unknown): unknown => {
  try {
    f()
  } catch (error) {
    return error
  }
}

/** Functions that are made from others give what those give. */

const values = [0, 1, 2, NaN]
const isEven = (n: number) => n % 2 === 0
const half = (n: number): Option.Option<number> => isEven(n) ? Option.some(n / 2) : Option.none()
const next = (n: number): Option.Option<number> => n < 2 ? Option.some(n + 1) : Option.none()
const nullish = (n: number) => n === 0 ? null : n === 1 ? undefined : n
const halfResult = (n: number): Result.Result<string, number> => isEven(n) ? Result.succeed(`${n / 2}`) : Result.fail(n)

const options = (self: Option.Option<number>) => {
  const isSome = Option.isSome(self)
  same(Option.andThen(self, half), Option.flatMap(self, half), "andThen of a function to an Option is flatMap")
  same(Option.andThen(self, (n) => n + 1), Option.map(self, (n) => n + 1), "of another function map")
  same(Option.andThen(self, Option.some("a")), Option.as(self, "a"), "of a value as")
  same(Option.andThen(self, "a"), Option.map(self, () => "a"), "and as is map of a constant")
  same(Option.asVoid(self), Option.as(self, undefined), "asVoid")
  same(Option.tap(self, half), Option.filter(self, isEven), "tap keeps the value if the other has one")
  same(Option.composeK(half, next)(1), Option.flatMap(half(1), next), "composeK")
  same(Option.flatMapNullishOr(self, nullish), Option.flatMap(self, Option.liftNullishOr(nullish)), "flatMapNullishOr")
  check(Option.exists(self, isEven) === Option.isSome(Option.filter(self, isEven)), "exists")
  check(Option.contains(self, 1) === Option.exists(self, (n) => n === 1), "contains")
  check(Option.containsWith<number>((a, b) => a === b)(self, 1) === Option.contains(self, 1), "containsWith")
  check(Option.toRefinement(half as (n: number) => Option.Option<number>)(2), "toRefinement")
  same(Option.filterMap(self, Filter.fromPredicateOption(half)), Option.flatMap(self, half), "filterMap")
  same(Option.partitionMap(self, halfResult), [
    Option.flatMap(self, (n) => Result.getSuccess(halfResult(n))),
    Option.flatMap(self, (n) => Option.getFailure(halfResult(n)))
  ], "partitionMap")
  same(Option.orElseSome(self, () => 5), Option.some(Option.getOrElse(self, () => 5)), "orElseSome")
  same(
    Option.bind(Option.bindTo(self, "a"), "b", ({ a }) => next(a)),
    Option.map(
      Option.flatMap(self, (a) => Option.map(next(a), (b) => [a, b] as const)),
      ([a, b]) => ({ a, b })
    ),
    "bindTo and bind"
  )
  same(Option.let(Option.bindTo(self, "a"), "b", ({ a }) => a), Option.map(self, (a) => ({ a, b: a })), "let")
  same(Option.getOrNull(self), isSome ? self.value : null, "getOrNull")
  same(Option.getOrUndefined(self), isSome ? self.value : undefined, "getOrUndefined")
  if (isSome) check(Object.is(Option.getOrThrow(self), self.value), "getOrThrow gives the value")
  else {
    const error = new Error("none")
    check(throws(() => Option.getOrThrowWith(self, () => error)) === error, "getOrThrowWith throws the error")
    check(throws(() => Option.getOrThrow(self)) instanceof Error, "getOrThrow throws")
  }
  for (const that of [Option.none<number>(), ...values.map(Option.some)]) {
    const or = Option.orElseResult(self, () => that)
    same(Option.map(or, Result.merge), Option.orElse(self, () => that), "orElseResult is orElse")
    check(Option.isNone(or) || Result.isFailure(or.value) === isSome, "with the side that it comes from")
    same(Option.lift2(Number.sum)(self, that), Option.zipWith(self, that, Number.sum), "lift2")
    same(
      Option.makeCombinerFailFast(Number.ReducerSum).combine(self, that),
      Option.zipWith(self, that, Number.sum),
      "makeCombinerFailFast has a value only from two"
    )
  }
}

const lifts = (n: number) => {
  same(Option.liftPredicate(isEven)(n), Option.filter(Option.some(n), isEven), "liftPredicate")
  same(Option.fromNullishOr(nullish(n)), Option.liftNullishOr(nullish)(n), "liftNullishOr")
  same(Result.liftPredicate(n, isEven, String), isEven(n) ? Result.succeed(n) : Result.fail(String(n)), "liftPredicate")
  same(
    Result.fromNullishOr(nullish(n), () => n),
    Result.fromOption(Option.fromNullishOr(nullish(n)), () => n),
    "nullish"
  )
}

const results = (self: Result.Result<number, string>) => {
  const isSuccess = Result.isSuccess(self)
  const more = (n: number): Result.Result<number, string> => n < 2 ? Result.succeed(n + 1) : Result.fail("big")
  same(Result.andThen(self, more), Result.flatMap(self, more), "andThen of a function to a Result is flatMap")
  same(Result.andThen(self, (n) => n + 1), Result.map(self, (n) => n + 1), "of another function map")
  same(Result.andThen(self, "a"), Result.map(self, () => "a"), "of a value map of a constant")
  let seen: unknown = "nothing"
  check(Result.tap(self, (n) => void (seen = n)) === self, "tap gives the same result")
  same(seen, isSuccess ? self.success : "nothing", "and calls the function with a success")
  same(
    Result.filterOrFail(self, isEven, String),
    Result.flatMap(self, (n): Result.Result<number, string> => isEven(n) ? Result.succeed(n) : Result.fail(String(n))),
    "filterOrFail"
  )
  same(Result.getOrNull(self), isSuccess ? self.success : null, "getOrNull")
  same(Result.getOrUndefined(self), isSuccess ? self.success : undefined, "getOrUndefined")
  same(Result.match(self, { onSuccess: String, onFailure: (e) => e }), Result.merge(Result.map(self, String)), "match")
  if (isSuccess) check(Object.is(Result.getOrThrow(self), self.success), "getOrThrow gives the success")
  else {
    check(throws(() => Result.getOrThrow(self)) === self.failure, "getOrThrow throws the failure")
    check(throws(() => Result.getOrThrowWith(self, (e) => `${e}!`)) === `${self.failure}!`, "getOrThrowWith")
  }
  same(
    Result.bind(Result.bindTo(self, "a"), "b", ({ a }) => more(a)),
    Result.flatMap(self, (a) => Result.map(more(a), (b) => ({ a, b }))),
    "bindTo and bind of results"
  )
  const equivalence = Result.makeEquivalence<number, string>(Object.is, (a, b) => a === b)
  for (const that of [Result.fail("a"), Result.fail("b"), ...values.map(Result.succeed)]) {
    check(equivalence(self, that) === Equal.equals(self, that), "makeEquivalence of the default ones is Equal")
  }
}

const filters = (n: number) => {
  const even = Filter.fromPredicate(isEven)
  const small = Filter.make((m: number) => m < 2 ? Result.succeed(m + 1) : Result.fail("big"))
  const [first, second] = [even(n), small(n)]
  const both = Result.isSuccess(first) && Result.isSuccess(second)
  const failure = Result.isFailure(first) ? first : second
  same(Filter.or(even, small)(n), Result.isSuccess(first) ? first : second, "or")
  same(Filter.zip(even, small)(n), both ? Result.succeed([first.success, second.success]) : failure, "zip")
  same(Filter.andLeft(even, small)(n), both ? first : failure, "andLeft")
  same(Filter.andRight(even, small)(n), both ? second : failure, "andRight")
  same(Filter.zipWith(even, small, Number.sum)(n), Filter.map(Filter.zip(even, small), ([a, b]) => a + b)(n), "zipWith")
  same(Filter.compose(small, even)(n), Result.flatMap(second as Result.Result<number, any>, even), "compose is flatMap")
  same(
    Filter.composePassthrough(small, even)(n),
    Result.mapError(Filter.compose(small, even)(n), () => n),
    "composePassthrough fails with the input"
  )
  same(Filter.mapFail(small, (e) => `${e}!`)(n), Result.mapError(second, (e) => `${e}!`), "mapFail")
  same(Filter.toOption(small)(n), Result.getSuccess(second), "toOption")
  same(Filter.toResult(small)(n), second, "toResult")
  check(Filter.toPredicate(even)(n) === isEven(n), "toPredicate(fromPredicate(p)) = p")
  same(Filter.equals([n])([n]), Result.succeed([n]), "equals")
  same(Filter.equalsStrict(n)(n), n === n ? Result.succeed(n) : Result.fail(n), "equalsStrict")
  same(
    Filter.try((m: number) => {
      if (m === 1) throw new Error("one")
      return m
    })(n),
    n === 1 ? Result.fail(1) : Result.succeed(n),
    "try"
  )
  check(Result.isSuccess(Filter.has(n)(new Set([0, 1]))) === (n < 2), "has")
}

const kinds = () => {
  const examples: ReadonlyArray<readonly [Filter.Filter<unknown, unknown>, unknown]> = [
    [Filter.string, ""],
    [Filter.number, NaN],
    [Filter.boolean, false],
    [Filter.bigint, BigInt(0)],
    [Filter.symbol, Symbol.for("a")],
    [Filter.date, new Date(0)]
  ]
  for (const [filter, own] of examples) {
    for (const [, value] of examples) {
      const result = filter(value)
      check(Result.isSuccess(result) === (value === own || own !== own && value !== value), "a filter for a type")
      check(Object.is(Result.merge(result), value), "keeps the value")
    }
  }
  const isDate = Filter.instanceOf(Date)
  check(Result.isSuccess(isDate(new Date(0))) && Result.isFailure(isDate({})), "instanceOf")
}

const exits = (self: Exit.Exit<number, string>) => {
  const isSuccess = Exit.isSuccess(self)
  check(Exit.isExit(self) && !Exit.isExit({}) && !Exit.isExit(null), "isExit")
  check(Result.merge(Exit.filterSuccess(self)) === self && Result.merge(Exit.filterFailure(self)) === self, "filters")
  check(Result.isSuccess(Exit.filterSuccess(self)) === isSuccess, "filterSuccess")
  check(Result.isSuccess(Exit.filterFailure(self)) === !isSuccess, "filterFailure")
  const value = Exit.filterValue(self)
  const cause = Exit.filterCause(self)
  if (isSuccess) check(Object.is(Result.merge(value), self.value) && Result.merge(cause) === self, "filterValue")
  else check(Result.merge(value) === self && Result.merge(cause) === self.cause, "filterCause")
  const error = Exit.findError(self)
  const defect = Exit.findDefect(self)
  check(Result.isSuccess(error) === Exit.hasFails(self), "findError finds one if there is one")
  check(Result.isSuccess(defect) === Exit.hasDies(self), "findDefect too")
  check(Result.isSuccess(error) || error.failure === self, "or gives the exit")
  same(Exit.findErrorOption(self), Result.getSuccess(error), "findErrorOption")
  same(Exit.getSuccess(self), Result.getSuccess(value), "getSuccess")
}

const errors = () => {
  const examples = [
    [Cause.NoSuchElementError, Cause.isNoSuchElementError, "NoSuchElementError"],
    [Cause.TimeoutError, Cause.isTimeoutError, "TimeoutError"],
    [Cause.IllegalArgumentError, Cause.isIllegalArgumentError, "IllegalArgumentError"],
    [Cause.ExceededCapacityError, Cause.isExceededCapacityError, "ExceededCapacityError"]
  ] as const
  for (const [make, , tag] of examples) {
    const error: Error & { readonly _tag: string } = new make("why")
    check(error instanceof Error && error._tag === tag && error.message === "why", "an error with its tag and message")
    for (const [, is, other] of examples) check(is(error) === (tag === other), "its guard knows it, and no other")
  }
  const unknown = new Cause.UnknownError("the cause", "why")
  check(Cause.isUnknownError(unknown) && unknown.cause === "the cause" && unknown.message === "why", "UnknownError")
  check(Cause.isDone(Cause.Done()) && !Cause.isDone("done"), "isDone")
}

/** Other numbers and `true` give only their text: repros/bugs/data-cause-prettyerrors-primitive.ts */
const pretty = () => {
  for (const value of [0, false, null, undefined]) {
    const messages = Cause.prettyErrors(Cause.fail(value)).map((error) => error.message)
    same(messages, [`Unknown error: ${value}`], "prettyErrors of a primitive")
  }
  const cause = Cause.combine(Cause.fail("a"), Cause.die("b"))
  same(Cause.prettyErrors(cause).map((error) => error.message), ["a", "b"], "an error for each reason, in their order")
  same(Cause.prettyErrors(Cause.empty), [], "none for the empty cause")
  same(Cause.prettyErrors(Cause.interrupt(1)).map((error) => error.name), ["InterruptError"], "one for interrupts")
}

const constants = () => {
  check(
    Function.constTrue() && !Function.constFalse() && Function.constNull() === null,
    "constTrue, constFalse, constNull"
  )
  check(Function.constUndefined() === undefined && Function.constVoid() === undefined, "constUndefined and constVoid")
  check(Function.compose((n: number) => n + 1, (n) => n * 2)(3) === 8, "compose runs the first function first")
  check(Function.cast(5) === 5 && Function.satisfies<number>()(5) === 5, "cast and satisfies give their argument")
  check(throws(() => Function.absurd(5 as never)) instanceof Error, "absurd throws")
  check(throws(() => Function.hole()) instanceof Error, "hole throws")
}

const transposed = () => {
  const positive = (n: number) => n > 0 ? Result.succeed(n * 2) : Result.fail("low")
  same(Result.transposeMapOption(Option.none<number>(), positive), Result.succeedNone, "transposeMapOption of none")
  same(Result.transposeMapOption(Option.some(2), positive), Result.succeedSome(4), "transposeMapOption of a success")
  same(Result.transposeMapOption(Option.some(0), positive), Result.fail("low"), "transposeMapOption of a failure")
  same(Result.failVoid, Result.fail(undefined), "failVoid")
}

/** The instances of structs and tuples look at each part with the instance of that part. */
const parts = () => {
  const modulo = Equivalence.make<number>((self, that) => self % 2 === that % 2)
  const sum = Combiner.make<number>((self, that) => self + that)
  const last = Combiner.last<number>()
  const all = [0, 1, 2].flatMap((a) => [0, 1, 2].map((b) => ({ a, b })))
  for (const x of all) {
    for (const y of all) {
      const isSame = modulo(x.a, y.a) && x.b === y.b
      const order = Number.Order(x.a, y.a) || -Number.Order(x.b, y.b)
      const [self, that] = [[x.a, x.b] as const, [y.a, y.b] as const]
      check(Struct.makeEquivalence({ a: modulo, b: Number.Equivalence })(x, y) === isSame, "Struct.makeEquivalence")
      check(Tuple.makeEquivalence([modulo, Number.Equivalence])(self, that) === isSame, "Tuple.makeEquivalence")
      check(Struct.makeOrder({ a: Number.Order, b: Order.flip(Number.Order) })(x, y) === order, "Struct.makeOrder")
      check(Tuple.makeOrder([Number.Order, Order.flip(Number.Order)])(self, that) === order, "Tuple.makeOrder")
      const struct = Struct.makeCombiner<{ readonly a: number; readonly b: number }>({ a: sum, b: last })
      same(struct.combine(x, y), { a: x.a + y.a, b: y.b }, "Struct.makeCombiner")
      const tuple = Tuple.makeCombiner<readonly [number, number]>([sum, last])
      same(tuple.combine(self, that), [x.a + y.a, y.b], "Tuple.makeCombiner")
    }
  }
}

/** What an unsafe function gives, or none when it throws. */
const attempt = <A>(f: () => A): Option.Option<A> => {
  try {
    return Option.some(f())
  } catch {
    return Option.none()
  }
}

const unsafe = () => {
  for (const n of [0, 0.1, -2.5, 1e-300, 1e300, NaN, Infinity]) {
    same(attempt(() => BigDecimal.fromNumberUnsafe(n)), BigDecimal.fromNumber(n), "BigDecimal.fromNumberUnsafe")
  }
  const rationals = [[0, 1], [-1, 2], [4, 9], [3, 1]].map(([n, d]) => Rational.makeUnsafe(BigInt(n), BigInt(d)))
  for (const self of rationals) {
    check(Rational.isNegative(self) === self.numerator < BigInt(0), "Rational.isNegative")
    check(Rational.isPositive(self) === self.numerator > BigInt(0), "Rational.isPositive")
    check(Rational.isInteger(self) === (self.denominator === BigInt(1)), "Rational.isInteger")
    for (const that of rationals) {
      same(attempt(() => Rational.divideUnsafe(self, that)), Rational.divide(self, that), "Rational.divideUnsafe")
    }
    for (const n of [-2, 0, 1, 2, 3]) {
      same(attempt(() => Rational.powUnsafe(self, n)), Rational.pow(self, n), "Rational.powUnsafe")
      if (n > 0) {
        same(attempt(() => Rational.nthRootUnsafe(self, n)), Rational.nthRoot(self, n), "Rational.nthRootUnsafe")
      }
    }
  }
  same(BigDecimal.fromBigInt(BigInt(-12)), BigDecimal.make(BigInt(-12), 0), "BigDecimal.fromBigInt")
}

const numbers = values.map(Option.some)
const cases: ReadonlyArray<() => void> = [
  ...[Option.none<number>(), ...numbers].map((self) => () => options(self)),
  ...values.map((n) => () => lifts(n)),
  ...[Result.fail("a"), ...values.map(Result.succeed)].map((self) => () => results(self)),
  ...values.map((n) => () => filters(n)),
  kinds,
  ...[
    Exit.succeed(1),
    Exit.fail("a"),
    Exit.die("b"),
    Exit.interrupt(1),
    Exit.failCause(Cause.empty),
    Exit.failCause(Cause.combine(Cause.die("b"), Cause.fail("a")))
  ].map((self) => () => exits(self)),
  errors,
  pretty,
  constants,
  transposed,
  parts,
  unsafe
]

let step = 0

/** Checks the next case. */
export const checksNext = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
