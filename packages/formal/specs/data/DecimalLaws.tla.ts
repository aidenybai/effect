// @mutant BigDecimal.ts :: const exp = tail.length - normalized.scale => const exp = tail.length + normalized.scale
// @mutant BigDecimal.ts :: return selfSign === -1 ? compareMagnitude(that, self) : compareMagnitude(self, that) => return compareMagnitude(self, that)
// @mutant BigDecimal.ts :: quotient += roundTerminal(remainder / den) => quotient += bigint0
// @mutant BigDecimal.ts :: const normalized = normalize(this) => const normalized = this
import * as BigDecimal from "effect/BigDecimal"
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"
import { fillPowersOfTen, forgetLastMatch } from "./Caches.ts"

fillPowersOfTen()
forgetLastMatch()

type Digits =
  | "0"
  | "1"
  | "-1"
  | "10"
  | "-12"
  | "1200"
  | "9007199254740993"
  | "-100000000000000000000000000000000000000000000000000"
type Scale = -300 | -16 | -15 | -1 | 0 | 1 | 15 | 16 | 17 | 101 | 300
type OtherScale = -300 | 0 | 1 | 100 | 102

const pow = (exponent: number) => BigInt(10) ** BigInt(exponent)
const same = BigDecimal.equals
const zero = BigDecimal.make(BigInt(0), 0)

/** The number of `self` in units of a scale that no decimal here exceeds. */
const UNIT = 700
const units = (self: BigDecimal.BigDecimal) => self.value * pow(UNIT - self.scale)

export const parsesWhatItFormats = (value: Digits, scale: Scale) => {
  const self = BigDecimal.make(BigInt(value), scale)
  const plain = BigDecimal.fromStringUnsafe(BigDecimal.format(self))
  const exponential = BigDecimal.fromStringUnsafe(BigDecimal.toExponential(self))
  check(units(plain) === units(self), "fromString(format(x)) = x")
  check(units(exponential) === units(self), "fromString(toExponential(x)) = x")
  check(Equal.equals(plain, self) && Hash.hash(plain) === Hash.hash(self), "equal decimals have the same hash")
  check(BigDecimal.format(plain) === BigDecimal.format(self), "equal decimals have the same format")
  check(BigDecimal.isInteger(self) === (units(self) % pow(UNIT) === BigInt(0)), "isInteger")
  check(
    BigDecimal.isZero(self) === (BigDecimal.sign(self) === 0)
      && BigDecimal.isNegative(self) === (BigDecimal.sign(self) === -1)
      && BigDecimal.isPositive(self) === (BigDecimal.sign(self) === 1),
    "the sign and its tests agree"
  )
  check(same(BigDecimal.abs(self), BigDecimal.max(self, BigDecimal.negate(self))), "abs is the larger of x and -x")
  forgetLastMatch()
}

export const ordersNumerically = (value: Digits, scale: Scale, other: Digits, otherScale: OtherScale) => {
  const self = BigDecimal.make(BigInt(value), scale)
  const that = BigDecimal.make(BigInt(other), otherScale)
  const expected = units(self) < units(that) ? -1 : units(self) > units(that) ? 1 : 0
  check(BigDecimal.Order(self, that) === expected, "the order is the one of the numbers")
  check(Equal.equals(self, that) === (expected === 0), "equal means the same number")
  check(expected !== 0 || Hash.hash(self) === Hash.hash(that), "equal decimals have the same hash")
  check(units(BigDecimal.sum(self, that)) === units(self) + units(that), "sum is exact")
  check(units(BigDecimal.subtract(self, that)) === units(self) - units(that), "subtract is exact")
  check(units(BigDecimal.multiply(self, that)) * pow(UNIT) === units(self) * units(that), "multiply is exact")
}

export const dividesToTheNearest = (value: Digits, scale: Scale, other: Digits, otherScale: OtherScale) => {
  const self = BigDecimal.make(BigInt(value), scale)
  const that = BigDecimal.make(BigInt(other), otherScale)
  const quotient = BigDecimal.divide(self, that)
  const remainder = BigDecimal.remainder(self, that)
  if (that.value === BigInt(0)) {
    check(Option.isNone(quotient) && Option.isNone(remainder), "no division by zero")
    return
  }
  const q = Option.getOrThrow(quotient)
  const r = Option.getOrThrow(remainder)

  const error = BigDecimal.abs(BigDecimal.subtract(BigDecimal.multiply(q, that), self))
  const halfUnit = BigDecimal.multiply(BigDecimal.abs(that), BigDecimal.make(BigInt(5), q.scale + 1))
  const digits = String(BigDecimal.abs(q).value).length
  check(same(error, zero) || digits >= 100, "digits are only dropped after 100 of them")
  check(BigDecimal.isLessThanOrEqualTo(error, halfUnit), "the quotient is within half a unit of its last digit")
  check(same(BigDecimal.divideUnsafe(self, that), q), "divideUnsafe is divide")

  check(units(r) === units(self) % units(that), "the remainder is the one of the numbers")
  check(same(BigDecimal.remainderUnsafe(self, that), r), "remainderUnsafe is remainder")
}

/** The doubles at the edges of each notation of a number. */
const numbers = [
  0,
  -0,
  1,
  -1.5,
  0.1,
  0.1 + 0.2,
  1e-6,
  1e-7,
  123456789012345680000,
  1e21,
  Number.MAX_SAFE_INTEGER,
  Number.MIN_SAFE_INTEGER,
  Number.MAX_VALUE,
  -Number.MIN_VALUE,
  2.2250738585072014e-308,
  Number.EPSILON,
  NaN,
  Infinity,
  -Infinity
]

export const keepsNumbers = (
  index: 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
) => {
  const n = numbers[index]
  const decimal = BigDecimal.fromNumber(n)
  check(Option.isSome(decimal) === Number.isFinite(n), "every finite number is a decimal")
  if (Option.isNone(decimal)) return
  check(BigDecimal.toNumberUnsafe(decimal.value) === n, "toNumberUnsafe(fromNumber(n)) = n")
  check(same(decimal.value, BigDecimal.fromStringUnsafe(String(n))), "fromNumber(n) = fromString(String(n))")
  forgetLastMatch()
}

const texts: ReadonlyArray<readonly [text: string, value: string | null, scale: number]> = [
  ["", "0", 0],
  ["-0", "0", 0],
  ["+1", "1", 0],
  [".5", "5", 1],
  ["-.5", "-5", 1],
  ["5.", "5", 0],
  ["0.0", "0", 1],
  ["1e3", "1", -3],
  ["1.50E-2", "150", 4],
  ["1e+0", "1", 0],
  ["1e-10000", "1", 10000],
  ["1e10000", "1", -10000],
  ["1e10001", null, 0],
  ["1e-10001", null, 0],
  [".", null, 0],
  ["-", null, 0],
  ["e1", null, 0],
  ["1e", null, 0],
  ["1e1.5", null, 0],
  ["1e99999999999999999999", null, 0],
  ["1.2.3", null, 0],
  ["1.-2", null, 0],
  ["0x10", null, 0],
  [" 1", null, 0],
  ["NaN", null, 0],
  ["Infinity", null, 0]
]

/** Every text of the table is read as the number that it writes, or rejected. */
export const readsText = () => {
  for (const [text, value, scale] of texts) {
    const decimal = BigDecimal.fromString(text)
    check(Option.isSome(decimal) === (value !== null), `fromString accepts a number: ${text}`)
    if (Option.isSome(decimal) && value !== null) {
      check(
        decimal.value.value === BigInt(value) && decimal.value.scale === scale,
        `fromString keeps the digits: ${text}`
      )
    }
  }
  forgetLastMatch()
}

type Small = "0" | "-3" | "25"

export const foldsAndBounds = (a: Small, b: Small, c: Small, scale: -1 | 0 | 200) => {
  const x = BigDecimal.make(BigInt(a), 0)
  const y = BigDecimal.make(BigInt(b), scale)
  const z = BigDecimal.make(BigInt(c), 1)
  check(same(BigDecimal.sumAll([x, y, z]), BigDecimal.sum(x, BigDecimal.sum(y, z))), "sumAll is the sum")
  check(
    same(BigDecimal.multiplyAll([x, y, z]), BigDecimal.multiply(x, BigDecimal.multiply(y, z))),
    "multiplyAll is the product"
  )
  check(same(BigDecimal.sumAll([]), zero), "the empty sum is 0")
  check(same(BigDecimal.multiplyAll([]), BigDecimal.make(BigInt(1), 0)), "the empty product is 1")

  const minimum = BigDecimal.min(x, y)
  const maximum = BigDecimal.max(x, y)
  check(same(BigDecimal.sum(minimum, maximum), BigDecimal.sum(x, y)), "min and max are x and y")
  const clamped = BigDecimal.clamp(z, { minimum, maximum })
  check(BigDecimal.between(clamped, { minimum, maximum }), "clamp is inside the bounds")
  check(
    BigDecimal.between(z, { minimum, maximum }) === same(clamped, z),
    "clamp keeps exactly the values inside the bounds"
  )
}
