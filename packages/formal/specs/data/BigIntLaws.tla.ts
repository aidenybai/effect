// @mutant BigInt.ts :: return abs(self) => return self
// @mutant BigInt.ts :: Option.some(-rootFloor(-self, degree)) => Option.some(-rootFloor(-self, degree + 1))
// @mutant BigInt.ts :: while (y < x) { => if (y < x) {
// @mutant BigInt.ts :: b < BigInt(Number.MIN_SAFE_INTEGER) => b < -BigInt(2 ** 60)
import * as BigInts from "effect/BigInt"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"

/** Around the limits of 32 bits, 53 bits, 64 bits and of a double. */
const numbers = [
  0n,
  1n,
  -1n,
  2n,
  -12n,
  18n,
  2n ** 31n,
  -(2n ** 32n) - 1n,
  2n ** 53n - 1n,
  -(2n ** 53n) + 1n,
  2n ** 53n,
  -(2n ** 53n),
  2n ** 64n * 3n,
  10n ** 30n,
  -(6n ** 40n),
  2n ** 1024n - 1n,
  -(10n ** 400n) - 1n
] as const
type Index = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16

const abs = (n: bigint) => n < 0n ? -n : n
const isSome = (option: Option.Option<unknown>, value: unknown) => Option.isSome(option) && option.value === value

/** Euclid.tla proves that these properties leave one gcd and one lcm. */
export const divisionLaws = (i: Index, j: Index) => {
  const [a, b] = [numbers[i], numbers[j]]
  if (b === 0n) {
    check(Option.isNone(BigInts.divide(a, b)), "no quotient of zero")
  } else {
    const quotient = Option.getOrThrow(BigInts.divide(a, b))
    const remainder = BigInts.remainder(a, b)
    check(quotient === BigInts.divideUnsafe(a, b), "divide and divideUnsafe agree")
    check(quotient * b + remainder === a && abs(remainder) < abs(b), "a = q b + r with |r| < |b|")
    check(remainder === 0n || remainder < 0n === a < 0n, "the remainder has the sign of the dividend")
  }
  const gcd = BigInts.gcd(a, b)
  const lcm = BigInts.lcm(a, b)
  check(gcd >= 0n && lcm >= 0n, "both are natural numbers")
  check(gcd === BigInts.gcd(b, a) && lcm === BigInts.lcm(b, a), "both commute")
  check(gcd * lcm === abs(a * b), "gcd * lcm = |a b|")
  if (gcd === 0n) {
    check(a === 0n && b === 0n, "only 0 and 0 have the gcd 0")
  } else {
    check(a % gcd === 0n && b % gcd === 0n, "the gcd divides both")
    check(BigInts.gcd(a / gcd, b / gcd) === 1n, "nothing more divides both")
  }
}

export const orderLaws = (i: Index, j: Index, k: Index) => {
  const [a, b, c] = [numbers[i], numbers[j], numbers[k]]
  check(BigInts.Order(a, b) === (a < b ? -1 : a > b ? 1 : 0), "Order is the one of the numbers")
  check(BigInts.isLessThan(a, b) === a < b && BigInts.isGreaterThan(a, b) === a > b, "isLessThan, isGreaterThan")
  check(BigInts.isLessThanOrEqualTo(a, b) === a <= b, "isLessThanOrEqualTo")
  check(BigInts.isGreaterThanOrEqualTo(a, b) === a >= b, "isGreaterThanOrEqualTo")
  check(BigInts.min(a, b) + BigInts.max(a, b) === a + b && BigInts.min(a, b) <= BigInts.max(a, b), "min and max")
  if (b <= c) {
    const clamped = BigInts.clamp(a, { minimum: b, maximum: c })
    check(b <= clamped && clamped <= c, "clamp gives a number of the range")
    check((clamped === a) === BigInts.between(a, { minimum: b, maximum: c }), "and keeps the ones that are in it")
  }
  check(BigInts.sumAll([a, b, c]) === a + b + c, "sumAll")
  check(BigInts.multiplyAll([a, b, c]) === a * b * c, "multiplyAll")
  check(BigInts.ReducerSum.combineAll([a, b, c]) === a + b + c, "ReducerSum")
  check(BigInts.ReducerMultiply.combineAll([a, b, c]) === a * b * c, "ReducerMultiply")
  check(BigInts.CombinerMax.combine(a, b) === BigInts.max(a, b), "CombinerMax")
  check(BigInts.CombinerMin.combine(a, b) === BigInts.min(a, b), "CombinerMin")
}

type Degree = 1 | 2 | 3 | 4 | 5 | 53 | 1024 | 9007199
/** IntegerRoot.tla proves that Newton's method gives this number from any start. */
export const rootLaws = (i: Index, degree: Degree, offset: -1 | 0 | 1) => {
  // A power and its neighbours, unless it is too large
  const n = degree < 6 ? numbers[i] ** BigInt(degree) + BigInt(offset) : numbers[i] + BigInt(offset)
  const root = BigInts.nthRoot(n, degree)
  if (n < 0n && degree % 2 === 0) {
    check(Option.isNone(root), "no even root of a negative number")
    return
  }
  const r = abs(Option.getOrThrow(root))
  check(n < 0n ? Option.getOrThrow(root) <= 0n : Option.getOrThrow(root) >= 0n, "the root has the sign of the radicand")
  // For the last degrees the root is 0 or 1, so the power below is small, and (r + 1) ** degree has more bits than n
  if (degree < 2000) {
    check(r ** BigInt(degree) <= abs(n) && abs(n) < (r + 1n) ** BigInt(degree), "it is the largest root below")
  } else {
    check(r === (n === 0n ? 0n : 1n), "a root of a large degree is 1")
  }
  if (degree === 2) check(isSome(BigInts.sqrt(n), r) && BigInts.sqrtUnsafe(n) === r, "sqrt is the second root")
  check(BigInts.nthRootUnsafe(n, degree) === Option.getOrThrow(root), "nthRootUnsafe agrees")
}

export const conversionLaws = (i: Index) => {
  const n = numbers[i]
  check(isSome(BigInts.fromString(String(n)), n), "fromString reads what String wrote")
  check(isSome(BigInts.fromString(` ${n}\n`), n), "with spaces around it")
  const isSafe = abs(n) <= 2n ** 53n - 1n
  check(Option.isSome(BigInts.toNumber(n)) === isSafe, "toNumber takes the safe integers")
  if (isSafe) {
    check(isSome(Option.flatMap(BigInts.toNumber(n), BigInts.fromNumber), n), "and fromNumber gives them back")
  }
  check(BigInts.increment(n) - n === 1n && n - BigInts.decrement(n) === 1n, "increment and decrement")
  check(BigInts.abs(n) === abs(n) && BigInts.sign(n) === (n < 0n ? -1 : n > 0n ? 1 : 0), "abs and sign")
}

type NotAnInteger = 0 | 1 | 2 | 3 | 4 | 5 | 6
export const rejectsTheRest = (i: NotAnInteger) => {
  const string = ["", " ", "1.5", "a", "1n", "--1", "1e3"][i]
  const number = [NaN, Infinity, -Infinity, 0.5, 2 ** 53, -(2 ** 53), 5e-324][i]
  check(Option.isNone(BigInts.fromString(string)), "fromString reads integers")
  check(Option.isNone(BigInts.fromNumber(number)), "fromNumber takes safe integers")
}
