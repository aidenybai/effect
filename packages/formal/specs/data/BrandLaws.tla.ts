// @heap 10000
// @mutant Brand.ts :: Option.getSuccess(result(input)) => Option.some(input as A)
// @mutant Brand.ts :: brands.flatMap( => brands.slice(0, 1).flatMap(
// @mutant Newtype.ts :: Optic.makeIso(value, cast) => Optic.makeIso(value, (carrier: any) => [carrier] as any)
import * as Brand from "effect/Brand"
import * as Equivalence from "effect/Equivalence"
import * as Newtype from "effect/Newtype"
import * as Number from "effect/Number"
import * as Option from "effect/Option"
import * as Order from "effect/Order"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

type Positive = Brand.Branded<number, "Positive">
const Positive = Brand.make<Positive>((n) => n > 0 || `${n} isn't positive`)
type Int = Brand.Branded<number, "Int">
const Int = Brand.make<Int>((n) => globalThis.Number.isInteger(n))
type Id = Brand.Branded<number, "Id">
const Id = Brand.nominal<Id>()
const PositiveInt = Brand.all(Positive, Int)
const Named = Brand.all(Id, Positive)
const Nominal = Brand.all(Id)

const constructors: ReadonlyArray<readonly [Brand.Constructor<any>, (n: number) => boolean]> = [
  [Positive, (n) => n > 0],
  [Int, (n) => globalThis.Number.isInteger(n)],
  [Id, () => true],
  [PositiveInt, (n) => n > 0 && globalThis.Number.isInteger(n)],
  [Named, (n) => n > 0],
  [Nominal, () => true]
]

const throws = (f: () => unknown): unknown => {
  try {
    f()
  } catch (error) {
    return error
  }
}

const numbers = [0, -0, 1, -1, 1.5, -1.5, NaN, Infinity]

/** The four ways to call a constructor agree, and a branded value is the value itself. */
const brands = (n: number) => {
  for (const [make, isValid] of constructors) {
    const expected = isValid(n)
    check(make.is(n) === expected, "is")
    const option = make.option(n)
    check(Option.isSome(option) === expected, "option")
    check(Option.isNone(option) || Object.is(option.value, n), "option has the value")
    const result = make.result(n)
    check(Result.isSuccess(result) === expected, "result")
    if (Result.isSuccess(result)) {
      check(Object.is(result.success, n) && Object.is(make(n), n), "the constructor gives the value")
    } else {
      check(result.failure._tag === "BrandError", "result fails with a BrandError")
      const error = throws(() => make(n))
      check(error instanceof Brand.BrandError, "the constructor throws it")
      check(error instanceof Brand.BrandError && error.message === result.failure.message, "with the same message")
    }
  }
  if (!(n > 0)) {
    const error = throws(() => Positive(n))
    check(
      error instanceof Brand.BrandError && error.message.includes(`${n} isn't positive`),
      "the message of the filter"
    )
  }
}

interface Meters extends Newtype.Newtype<"Meters", number> {}

const newtypes = (n: number) => {
  const iso = Newtype.makeIso<Meters>()
  const meters = iso.set(n)
  check(Object.is(iso.get(meters), n) && Object.is(Newtype.value(meters), n), "from a carrier and back")
  check(iso.set(iso.get(meters)) === meters || n !== n, "from a newtype and back")
  const equivalence = Newtype.makeEquivalence<Meters>(Equivalence.strictEqual())
  const order = Newtype.makeOrder<Meters>(Order.Number)
  const combiner = Newtype.makeCombiner<Meters>(Number.ReducerSum)
  const reducer = Newtype.makeReducer<Meters>(Number.ReducerSum)
  for (const m of numbers) {
    const others = iso.set(m)
    check(equivalence(meters, others) === (n === m), "makeEquivalence is the one of the carrier")
    check(order(meters, others) === Order.Number(n, m), "makeOrder too")
    check(Object.is(Newtype.value(combiner.combine(meters, others)), n + m), "makeCombiner too")
    check(Object.is(Newtype.value(reducer.combineAll([meters, others])), 0 + n + m), "makeReducer too")
  }
}

const cases: ReadonlyArray<() => void> = numbers.flatMap((n) => [() => brands(n), () => newtypes(n)])

let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
