// @mutant BigDecimal.ts :: if (isNegative(self) && isGreaterThan(truncated, self)) { => if (isGreaterThan(truncated, self) && false) {
// @mutant BigDecimal.ts :: : floor(sum(self, make(bigint5, scale + 1)), scale) => : ceil(sum(self, make(bigint_5, scale + 1)), scale)
// @mutant Rational.ts :: return quotient % bigint2 === bigint0 ? bigint0 : awayFromZero => return awayFromZero
import * as BigDecimal from "effect/BigDecimal"
import * as Rational from "effect/Rational"
import { check } from "../../src/World.ts"

const modes: ReadonlyArray<BigDecimal.RoundingMode> = [
  "ceil",
  "floor",
  "to-zero",
  "from-zero",
  "half-ceil",
  "half-floor",
  "half-to-zero",
  "half-from-zero",
  "half-even",
  "half-odd"
]
const near = [0, 1, 4, 5, 6, 9, 10, 11, 14, 15, 16, 24, 25, 26, 49, 50, 51, 105, 149, 150, 151]
const numerators = [...near, ...near.slice(1).map((n) => -n)]
const digits = [1, 2]

let call = { mode: "none", n: 0, d: 1, decimal: 0, rational: 0 }
let count = 0

/** Rounds the next numerator, with every mode in turn. */
export const next = () => {
  if (count === modes.length * numerators.length * digits.length) return
  const mode = modes[count % modes.length]
  const n = numerators[Math.floor(count / modes.length) % numerators.length]
  const digit = digits[Math.floor(count / modes.length / numerators.length)]
  const d = 10 ** digit
  const decimal = BigDecimal.round(BigDecimal.make(BigInt(n), digit), { mode, scale: 0 })
  const rational = Rational.toBigDecimal(Rational.makeUnsafe(BigInt(n), BigInt(d)), { mode, scale: 0 })
  check(decimal.scale === 0 && rational.scale === 0, "the scale is the requested one")
  call = { mode, n, d, decimal: Number(decimal.value), rational: Number(rational.value) }
  count++
}

/** @refines ./Rounding.tla */
export const refinesRounding = () => ({ call })
