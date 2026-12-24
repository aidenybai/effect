// @mutant Option.ts :: isSome(self) ? (isSome(that) ? O(self.value, that.value) : 1) : -1 => isSome(self) ? (isSome(that) ? O(self.value, that.value) : -1) : 1
// @mutant Option.ts :: (a == null ? none() : some(a as NonNullable<A>)) => (!a ? none() : some(a as NonNullable<A>))
// @mutant UndefinedOr.ts :: if (self === undefined) return that => if (self === undefined) return undefined
// @mutant Filter.ts :: if (Result.isFailure(leftResult)) return leftResult as Result.Result<never, FailL | FailR> => if (Result.isFailure(leftResult)) return Result.fail(input) as any
import * as Combiner from "effect/Combiner"
import * as Equal from "effect/Equal"
import * as Equivalence from "effect/Equivalence"
import * as Filter from "effect/Filter"
import * as Hash from "effect/Hash"
import * as Option from "effect/Option"
import * as Order from "effect/Order"
import * as Reducer from "effect/Reducer"
import * as Result from "effect/Result"
import * as UndefinedOr from "effect/UndefinedOr"
import { check } from "../../src/World.ts"

/** Values that a truthiness test or `===` would confuse. */
const values = [undefined, null, 0, -0, NaN, "", false, "a"] as const
type ValueIndex = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7
type Value = (typeof values)[number]
const throwing = () => {
  throw new Error("this branch isn't chosen")
}

export const keepsEveryValue = (i: ValueIndex, j: ValueIndex) => {
  const [a, b] = [values[i], values[j]]
  const some = Option.some(a)
  check(Option.isSome(some) && Object.is(some.value, a), "some keeps the value")
  check(Object.is(Option.getOrElse(some, throwing), a), "getOrElse doesn't look at the value")
  check(Object.is(Option.getOrThrow(some), a), "neither does getOrThrow")
  check(Option.orElse(some, throwing) === some, "nor orElse")
  check(Equal.equals(Option.toArray(some), [a]) && Option.toArray(Option.none()).length === 0, "toArray has the value")
  check(Equal.equals(Option.fromIterable([a, b]), some), "fromIterable takes the first value")
  check(Option.isNone(Option.fromNullishOr(a)) === (a === null || a === undefined), "fromNullishOr drops both")
  check(Option.isNone(Option.fromNullOr(a)) === (a === null), "fromNullOr drops null")
  check(Option.isNone(Option.fromUndefinedOr(a)) === (a === undefined), "fromUndefinedOr drops undefined")
  check(Equal.equals(Option.some(a), Option.some(b)) === Equal.equals(a, b), "options are equal when their values are")
  check(!Equal.equals(Option.some(a), Option.none()), "some is never none")
  check(!Equal.equals(Result.succeed(a), Result.fail(a)), "a success is never a failure")
  if (Equal.equals(a, b)) {
    check(Hash.hash(Option.some(a)) === Hash.hash(Option.some(b)), "equal options have the same hash")
    check(Hash.hash(Result.fail(a)) === Hash.hash(Result.fail(b)), "equal results have the same hash")
  }
  check(Option.contains(some, b) === Equal.equals(a, b), "contains compares with Equal")
  check(Object.is(Result.merge(Result.fail(a)), a) && Object.is(Result.merge(Result.succeed(a)), a), "merge unwraps")
}

type OptionCode = 0 | 1 | 2 | 3
const toOption = (code: OptionCode): Option.Option<number> => code === 3 ? Option.none() : Option.some(code)
const toUndefinedOr = (code: OptionCode) => code === 3 ? undefined : code

/** Several functions do the same as a simpler one. */
export const derivesTheRest = (i: OptionCode, j: OptionCode, k: OptionCode) => {
  const [x, y, z] = [toOption(i), toOption(j), toOption(k)]
  const isSame = (a: unknown, b: unknown, name: string) => check(Equal.equals(a, b), name)
  isSame(Option.zipRight(x, y), Option.map(Option.product(x, y), ([, b]) => b), "zipRight")
  isSame(Option.zipLeft(x, y), Option.map(Option.product(x, y), ([a]) => a), "zipLeft")
  isSame(Option.all([x, y, z]), Option.productMany(x, [y, z]), "all and productMany")
  isSame(Option.all({ a: x, b: y }), Option.zipWith(x, y, (a, b) => ({ a, b })), "all of a record")
  isSame(Option.firstSomeOf([x, y, z]), Option.orElse(x, () => Option.orElse(y, () => z)), "firstSomeOf")
  isSame(Option.flatten(Option.some(x)), x, "flatten")
  isSame(
    Option.reduceCompact([x, y, z], 0, (a, b) => a + b),
    Option.getOrElse(x, () => 0) + Option.getOrElse(y, () => 0) + Option.getOrElse(z, () => 0),
    "reduceCompact"
  )
  isSame(
    Option.gen(function*() {
      return (yield* x) + (yield* y)
    }),
    Option.zipWith(x, y, (a, b) => a + b),
    "gen"
  )
  isSame(
    Result.gen(function*() {
      return (yield* Result.fromOption(x, () => "x")) + (yield* Result.fromOption(y, () => "y"))
    }),
    Option.isNone(x) ? Result.fail("x") : Option.isNone(y) ? Result.fail("y") : Result.succeed(x.value + y.value),
    "Result.gen stops at the first failure"
  )
  isSame(
    Result.all([Result.fromOption(x, () => "x"), Result.fromOption(y, () => "y")]),
    Option.isNone(x) ? Result.fail("x") : Option.isNone(y) ? Result.fail("y") : Result.succeed([x.value, y.value]),
    "Result.all stops at the first failure"
  )
  isSame(Result.transposeOption(Option.some(Result.succeed(i))), Result.succeed(Option.some(i)), "transposeOption")

  const O = Option.makeOrder(Order.Number)
  const E = Option.makeEquivalence(Equivalence.Number)
  check(O(x, x) === 0 && O(x, y) === -O(y, x) + 0, "makeOrder is antisymmetric")
  check(O(x, y) > 0 || O(y, z) > 0 || O(x, z) <= 0, "makeOrder is transitive")
  check(E(x, y) === (O(x, y) === 0), "makeEquivalence agrees with makeOrder")
  check(Option.isSome(x) || O(x, y) <= 0, "none comes first")
}

/** UndefinedOr does the same as Option on values that are never undefined. */
export const undefinedOrIsOption = (i: OptionCode, j: OptionCode) => {
  const [x, y] = [toUndefinedOr(i), toUndefinedOr(j)]
  const sum = Combiner.make((a: number, b: number) => a + b)
  const total = Reducer.make((a: number, b: number) => a + b, 0)
  check(UndefinedOr.map(x, (a) => a + 1) === Option.getOrUndefined(Option.map(toOption(i), (a) => a + 1)), "map")
  check(
    UndefinedOr.makeReducer(sum).combine(x, y) ===
      Option.getOrUndefined(Option.makeReducer(sum).combine(toOption(i), toOption(j))),
    "makeReducer"
  )
  check(
    UndefinedOr.makeReducerFailFast(total).combineAll([x, y]) ===
      Option.getOrUndefined(Option.makeReducerFailFast(total).combineAll([toOption(i), toOption(j)])),
    "makeReducerFailFast"
  )
  check(UndefinedOr.match(x, { onUndefined: () => -1, onDefined: (a) => a }) === (x ?? -1), "match")
}

const isOdd = Filter.fromPredicate((n: number) => n % 2 === 1)
const half = Filter.make((n: number) => n % 2 === 0 ? Result.succeed(n / 2) : Result.fail(`${n} is odd`))

export const filtersConvert = (n: 0 | 1 | 2 | 3 | 4) => {
  check(Filter.toPredicate(isOdd)(n) === (n % 2 === 1), "toPredicate undoes fromPredicate")
  check(Equal.equals(Filter.toOption(half)(n), Result.getSuccess(half(n))), "toOption keeps the success")
  check(
    Equal.equals(Filter.fromPredicateOption(Filter.toOption(half))(n), n % 2 === 0 ? half(n) : Result.fail(n)),
    "and back"
  )
  check(Equal.equals(Filter.toResult(half)(n), half(n)), "toResult changes nothing")
  const both = Filter.zip(half, isOdd)(n)
  check(
    Equal.equals(both, n % 2 === 1 ? Result.fail(`${n} is odd`) : Result.fail(n)),
    "zip fails like the first filter that fails"
  )
  check(Equal.equals(Filter.andLeft(isOdd, isOdd)(n), isOdd(n)), "andLeft keeps the left value")
  check(
    Equal.equals(Filter.mapFail(half, () => "odd")(n), Result.mapError(half(n), () => "odd")),
    "mapFail is mapError"
  )
}
