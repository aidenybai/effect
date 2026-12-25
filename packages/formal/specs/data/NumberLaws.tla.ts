// @mutant Number.ts :: if (precision > 0 && Number.isInteger(precision) && Number.isInteger(self)) { => if (precision < 0) {
// @mutant Number.ts :: return remainder === 0 ? Math.sign(self) * globalThis.Number.MIN_VALUE : remainder => return remainder
// @mutant Number.ts :: return self < 0 || Object.is(self, -0) ? -0 : 0 => return 0
// @mutant Number.ts :: if (s.trim() === "") { => if (s === "") {
import * as Num from "effect/Number"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"

const numbers = [
  0,
  -0,
  1,
  -1,
  2.5,
  -2.5,
  1.005,
  8.345,
  -0.4999,
  0.49999999999999994,
  1e-7,
  5e-324,
  -2.17e-322,
  2.2250738585072014e-308,
  4503599627370495.5,
  -123456.7891,
  9007199254740991,
  1e21,
  1.7976931348623157e308,
  Infinity,
  -Infinity,
  NaN
]
type Index = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21

const zero = BigInt(0)
const magnitude = (n: bigint) => n < zero ? -n : n

/** The fraction that a finite double is, exactly. */
const fractionOf = (n: number): readonly [numerator: bigint, denominator: bigint] => {
  let numerator = n
  let denominator = BigInt(1)
  while (!Number.isInteger(numerator)) {
    numerator *= 2
    denominator *= BigInt(2)
  }
  return [BigInt(numerator), denominator]
}

/** The integer and the power of ten that `String(n)` writes. */
const decimalOf = (n: number): readonly [coefficient: bigint, exponent: number] => {
  const [digits, exponent] = n.toExponential().split("e")
  const point = digits.indexOf(".")
  return [
    BigInt(digits.replace(".", "")),
    Number(exponent) - (point === -1 ? 0 : digits.length - point - 1)
  ]
}

/**
 * The result is an integer of `10 ** -precision` units, and the nearest one up to the rounding of one product of
 * doubles.
 *
 * Not for a negative precision, a power of ten that no double holds, or a product that isn't a safe integer: there the
 * result can be wrong, or infinite (repros/bugs/data-number-round-factor.ts).
 */
export const roundIsNearest = (i: Index, precision: 0 | 1 | 2 | 3 | 7 | 15 | 22) => {
  const self = numbers[i]
  if (!Number.isFinite(self)) return check(Object.is(Num.round(self, precision), self), "round keeps NaN and infinity")
  if (Math.abs(self) * 10 ** precision > Number.MAX_SAFE_INTEGER) return
  const out = Num.round(self, precision)
  const units = Math.round(out * 10 ** precision)
  check(Number(`${units}e-${precision}`) === out, "no more decimals than the precision")
  const [numerator, denominator] = fractionOf(self)
  const exact = numerator * BigInt(10) ** BigInt(precision)
  const error = magnitude(BigInt(units) * denominator - exact)
  const ulps = BigInt(2) ** BigInt(53)
  check(BigInt(2) * error * ulps <= denominator * ulps + BigInt(2) * magnitude(exact), "the nearest number")
  check(Object.is(Num.round(out, precision), out), "round(round(x)) = round(x)")
}

export const roundKeepsIntegers = (i: Index, precision: 1 | 2 | 22 | 308 | 400) => {
  const self = numbers[i]
  if (Number.isInteger(self)) check(Object.is(Num.round(self, precision), self), "an integer has no decimals to round")
}

export const remainderIsExact = (i: Index, k: Index) => {
  const self = numbers[i]
  const divisor = numbers[k]
  const out = Num.remainder(self, divisor)
  if (!Number.isFinite(self) || !Number.isFinite(divisor) || divisor === 0) {
    return check(Number.isNaN(out), "no remainder")
  }
  check((1 / out < 0) === (1 / self < 0), "the sign is the one of the dividend, also for zero")
  check(Math.abs(out) < Math.abs(divisor) || Math.abs(divisor) === Number.MIN_VALUE, "smaller than the divisor")
  // An integer has an exact value, which its shortest digits are not above 2 ** 53
  const [a, x] = Number.isInteger(self) ? [BigInt(self), 0] : decimalOf(self)
  const [b, y] = Number.isInteger(divisor) ? [BigInt(divisor), 0] : decimalOf(divisor)
  const exponent = Math.min(x, y)
  const exact = (a * BigInt(10) ** BigInt(x - exponent)) % (b * BigInt(10) ** BigInt(y - exponent))
  const nearest = Number(`${exact}e${exponent}`)
  // The least number stands for a remainder too small for a double, as 0 says that the divisor divides the dividend
  check(
    nearest === 0 && exact !== zero ? Math.abs(out) === Number.MIN_VALUE : out === nearest,
    "exact on decimals"
  )
}

export const nextPow2IsSmallest = (exponent: 1 | 2 | 3 | 29 | 31 | 52 | 53 | 1000 | 1022, part: 0 | 1 | 2 | 3) => {
  const power = 2 ** exponent
  const below = power * (1 - 2 ** -53)
  check(Num.nextPow2(power) === power, "a power of 2 stays")
  check(Num.nextPow2(below) === power, "just below one")
  check(Num.nextPow2(power * (1 + [2 ** -52, 0.25, 0.5, 1][part])) === power * 2, "just above one")
  for (const n of [0, 1, 0.1, 5e-324]) check(Num.nextPow2(n) === 2, "2 is the least result")
}

export const parsesWhatItWrites = (i: Index) => {
  const self = numbers[i]
  const parsed = Option.getOrThrow(Num.parse(String(self)))
  check(Object.is(parsed, self + 0), "parse(String(x)) = x")
  if (Number.isNaN(self)) return
  check(Object.is(Option.getOrThrow(Num.parse(` ${self}\n`)) + 0, self + 0), "parse ignores space around a number")
}

export const rejectsOtherTexts = () => {
  for (const text of ["", " ", "\n\t", "a", "1a", "1 2", "1,5", "--1", "infinity", "nan", "1n", "0x", "e1"]) {
    check(Option.isNone(Num.parse(text)), `not a number: ${JSON.stringify(text)}`)
  }
}

export const operatorsAreTheOnesOfDoubles = (i: Index, k: Index) => {
  const x = numbers[i]
  const y = numbers[k]
  check(Object.is(Num.sum(x, y), Num.sum(y, x)), "sum is commutative")
  check(Object.is(Num.multiply(x, y), Num.multiply(y, x)), "multiply is commutative")
  check(Object.is(Num.sum(y)(x), x + y) && Object.is(Num.subtract(y)(x), x - y), "the data-last forms agree")
  check(Num.subtract(x, y) + 0 === -Num.subtract(y, x) + 0 || Number.isNaN(x - y), "subtract is antisymmetric")
  check(Option.isNone(Num.divide(x, y)) === (y === 0), "divide has no result for zero only")
  if (y !== 0) check(Object.is(Num.divideUnsafe(x, y), x / y), "and is the quotient")
  check(Num.sign(x) === (Number.isNaN(x) ? -1 : Math.sign(x) + 0), "sign, with NaN below every number")
}

export const clampStaysBetween = (i: Index, low: Index, high: Index) => {
  const self = numbers[i]
  const minimum = numbers[low]
  const maximum = numbers[high]
  if (Num.isGreaterThan(minimum, maximum)) return
  const out = Num.clamp(self, { minimum, maximum })
  check(Num.between(out, { minimum, maximum }), "clamp gives a number of the range")
  check(!Num.between(self, { minimum, maximum }) || Object.is(out, self), "and keeps one that is in it")
  if (Number.isNaN(self)) check(Object.is(out, minimum), "NaN becomes the minimum")
}

const same = (x: number, y: number) => Object.is(x + 0, y + 0)

export const reducersAgree = (i: Index, k: Index, l: 0 | 4 | 11 | 18 | 19) => {
  const xs = [numbers[i], numbers[k], numbers[l]]
  check(same(Num.ReducerSum.combineAll(xs), Num.sumAll(xs)), "ReducerSum is sumAll")
  check(same(Num.ReducerMultiply.combineAll(xs), Num.multiplyAll(xs)), "ReducerMultiply is multiplyAll")
  check(same(Num.ReducerMax.combineAll(xs), Math.max(...xs)), "ReducerMax")
  check(same(Num.ReducerMin.combineAll(xs), Math.min(...xs)), "ReducerMin")
  for (const reducer of [Num.ReducerSum, Num.ReducerMultiply, Num.ReducerMax, Num.ReducerMin]) {
    check(same(reducer.combine(reducer.initialValue, xs[0]), xs[0]), "the initial value is an identity")
    check(reducer.combineAll([]) === reducer.initialValue, "and the result for no numbers")
  }
}
