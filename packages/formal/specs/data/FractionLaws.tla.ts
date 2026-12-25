// @mutant Rational.ts :: if (remainder > half || (remainder === half && (rounded & bigint1) === bigint1)) { => if (remainder >= half) {
// @mutant Rational.ts :: quotient |= bigint1 => quotient |= bigint0
// @mutant Rational.ts :: const exponent = Math.max(bitLength(quotient) - shift - MANTISSA_BITS, MIN_SUBNORMAL_EXPONENT) => const exponent = bitLength(quotient) - shift - MANTISSA_BITS
// @mutant Rational.ts :: while (!Number.isInteger(scaled)) { => while (!Number.isInteger(scaled) && exponent < 1000) {
import * as BigDecimal from "effect/BigDecimal"
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as Option from "effect/Option"
import * as Rational from "effect/Rational"
import { check } from "../../src/World.ts"
import { fillPowersOfTen, forgetLastMatch } from "./Caches.ts"

fillPowersOfTen()
forgetLastMatch()
// The source has one 0 and one 1, and remembers their hashes.
Hash.hash(Rational.sumAll([]))
Hash.hash(Rational.multiplyAll([]))

const same = (self: Rational.Rational, that: Rational.Rational) =>
  Equal.equals(self, that) && Rational.Equivalence(self, that) && Hash.hash(self) === Hash.hash(that)
const power = (base: number, exponent: number) => BigInt(base) ** BigInt(exponent)

type Fraction =
  | "0"
  | "1"
  | "-1"
  | "1/2"
  | "-2/3"
  | "7/12"
  | "-9007199254740993/9007199254740992"
  | "340282366920938463463374607431768211457/36893488147419103232"

/** Fields, with the order. */
export const isAField = (a: Fraction, b: Fraction, c: "0" | "-5/6" | "9007199254740993/2" | "1/3") => {
  const [x, y, z] = [a, b, c].map(Rational.fromStringUnsafe)
  const { divide, multiply, negate, subtract, sum } = Rational
  check(same(sum(x, y), sum(y, x)) && same(multiply(x, y), multiply(y, x)), "commutative")
  check(same(sum(sum(x, y), z), sum(x, sum(y, z))), "sum is associative")
  check(same(multiply(multiply(x, y), z), multiply(x, multiply(y, z))), "multiply is associative")
  check(same(multiply(x, sum(y, z)), sum(multiply(x, y), multiply(x, z))), "multiply distributes")
  check(same(subtract(x, y), sum(x, negate(y))) && same(sum(subtract(x, y), y), x), "subtract undoes sum")
  check(same(Rational.sumAll([x, y, z]), sum(x, sum(y, z))), "sumAll")
  check(same(Rational.multiplyAll([x, y, z]), multiply(x, multiply(y, z))), "multiplyAll")
  const quotient = divide(x, y)
  check(Option.isNone(quotient) === Rational.isZero(y), "only a division by zero has no result")
  if (Option.isSome(quotient)) check(same(multiply(quotient.value, y), x), "multiply undoes divide")

  const order = Rational.Order(x, y)
  check(order === Rational.sign(subtract(x, y)), "the order is the sign of the difference")
  check(Rational.Order(sum(x, z), sum(y, z)) === order, "sum keeps the order")
  check((order === 0) === same(x, y), "the order is total")
  const bounds = { minimum: Rational.min(x, y), maximum: Rational.max(x, y) }
  const clamped = Rational.clamp(z, bounds)
  check(Rational.between(clamped, bounds), "clamp is inside the bounds")
  check(Rational.between(z, bounds) === same(clamped, z), "clamp keeps the values inside the bounds")
  check(same(Rational.fromStringUnsafe(Rational.format(x)), x), "fromString(format(x)) = x")
  forgetLastMatch()
}

export const powersAndRoots = (a: Fraction, m: -3 | -1 | 0 | 1 | 2 | 5, n: -2 | 0 | 3) => {
  const x = Rational.fromStringUnsafe(a)
  const [p, q, r] = [Rational.pow(x, m), Rational.pow(x, n), Rational.pow(x, m + n)]
  check(Option.isNone(p) === (Rational.isZero(x) && m < 0), "only zero has no negative power")
  if (Option.isSome(p) && Option.isSome(q) && Option.isSome(r)) {
    check(same(Rational.multiply(p.value, q.value), r.value), "x ** m * x ** n = x ** (m + n)")
  }
  if (Option.isSome(p) && m > 0) {
    const root = Rational.nthRoot(p.value, m)
    const expected = m % 2 === 0 ? Rational.abs(x) : x
    check(Option.isSome(root) && same(root.value, expected), "nthRoot undoes pow")
  }
  forgetLastMatch()
}

export const readsText = () => {
  const accepted = { "6/4": "3/2", "+6/-4": "-3/2", "-0": "0/1", "0/-5": "0/1", "12": "12/1" }
  for (const [text, expected] of Object.entries(accepted)) {
    check(Rational.format(Rational.fromStringUnsafe(text)) === expected, `reads ${text}`)
  }
  for (const text of ["", "/", "1/", "/2", "1/0", "0/0", " 1", "1 /2", "1.5", "1e3", "0x1", "1/2/3", "1\n", "--1"]) {
    check(Option.isNone(Rational.fromString(text)), `rejects ${JSON.stringify(text)}`)
  }
  forgetLastMatch()
}

/** The doubles next to every change of the format. */
const doubles = [
  0,
  -0,
  0.1,
  -1.5,
  1 / 3,
  Number.MAX_SAFE_INTEGER,
  -Number.MAX_SAFE_INTEGER - 1,
  Number.MAX_VALUE,
  Number.MIN_VALUE,
  -3 * Number.MIN_VALUE,
  2 ** -1022,
  2 ** -1022 - 2 ** -1074,
  2 ** -1022 + 2 ** -1074,
  2 ** 53 - 1,
  2 ** 971,
  2 - 2 ** -52
]

export const keepsDoubles = (i: 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15) => {
  const n = doubles[i]
  const exact = Rational.fromNumberUnsafe(n)
  check(Rational.toNumberUnsafe(exact) === n, "toNumberUnsafe(fromNumber(n)) = n")
  check(Rational.sign(exact) === Math.sign(n) + 0, "the sign is kept")
  check(same(Rational.fromNumberUnsafe(-n), Rational.negate(exact)), "fromNumber(-n) = -fromNumber(n)")
}

/**
 * A mantissa of 53 bits and `extra` 128ths of its last bit, times a power of two. The result is known: the mantissa,
 * or its even neighbour at 64/128.
 */
export const roundsTiesToEven = (
  odd: boolean,
  extra: 0 | 1 | 63 | 64 | 65 | 127,
  sticky: -1 | 0 | 1,
  exponent: -1074 | -1000 | -60 | 0 | 900,
  negative: boolean
) => {
  const mantissa = power(2, 52) + BigInt(odd ? 5 : 6)
  // extra / 128 + sticky / (128 * 3 ** 50), so the denominator isn't a power of two
  const scale = BigInt(128) * power(3, 50)
  const n = mantissa * scale + BigInt(extra) * power(3, 50) + BigInt(sticky)
  const above = extra > 64 || (extra === 64 && sticky > 0) || (extra === 64 && sticky === 0 && odd)
  const expected = Number(mantissa + BigInt(above ? 1 : 0)) * 2 ** exponent
  const magnitude = exponent >= 0
    ? Rational.makeUnsafe(n * power(2, exponent), scale)
    : Rational.makeUnsafe(n, scale * power(2, -exponent))
  const actual = Rational.toNumberUnsafe(negative ? Rational.negate(magnitude) : magnitude)
  check(actual === (negative ? -expected : expected), "the nearest double, an even one at a tie")
}

/** `units / 128` of the smallest double. */
export const roundsSubnormals = (units: 1 | 63 | 64 | 65 | 128 | 191 | 192 | 193 | 320 | 448, thirds: -1 | 0 | 1) => {
  const n = Rational.makeUnsafe(BigInt(units * 3 + thirds), BigInt(3 * 128) * power(2, 1074))
  const whole = Math.floor((units * 3 + thirds) / 384)
  const rest = units * 3 + thirds - whole * 384
  const expected = rest > 192 || (rest === 192 && whole % 2 === 1) ? whole + 1 : whole
  check(Rational.toNumberUnsafe(n) === expected * Number.MIN_VALUE, "the nearest subnormal, an even one at a tie")
}

export const overflows = (below: boolean, negative: boolean) => {
  // Halfway between the largest double and 2 ** 1024
  const limit = power(2, 1024) - power(2, 970)
  const n = Rational.fromBigInt((below ? limit - BigInt(1) : limit) * BigInt(negative ? -1 : 1))
  const expected = below ? Number.MAX_VALUE : Infinity
  check(Rational.toNumberUnsafe(n) === (negative ? -expected : expected), "infinity from the midpoint on")
}

export const convertsDecimals = (
  value: "0" | "-1" | "25" | "1200" | "-99999999999999999999",
  scale: -20 | -1 | 0 | 2 | 40
) => {
  const decimal = BigDecimal.make(BigInt(value), scale)
  const exact = Rational.fromBigDecimal(decimal)
  check(same(exact, Rational.fromBigDecimal(BigDecimal.normalize(decimal))), "equal decimals give one fraction")
  check(
    BigDecimal.equals(Rational.toBigDecimal(exact, { scale: Math.max(scale, 0) }), decimal),
    "toBigDecimal(fromBigDecimal(x)) = x"
  )
}
