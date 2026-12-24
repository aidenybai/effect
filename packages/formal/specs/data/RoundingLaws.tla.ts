// @mutant Rational.ts :: : canonical(normalized.value * bigint10 ** BigInt(-normalized.scale), bigint1) => : canonical(normalized.value, bigint1)
import * as BigDecimal from "effect/BigDecimal"
import * as Rational from "effect/Rational"
import { check } from "../../src/World.ts"

// Fills the cache of powers of ten, which would otherwise be a state of the model.
for (let scale = 0; scale <= 100; scale++) {
  BigDecimal.equals(BigDecimal.make(BigInt(1), scale), BigDecimal.make(BigInt(1), 0))
}

/** Digits that TLC's integers can't hold, at scales on both sides of zero. */
export const agreesOnHugeValues = (
  mode: BigDecimal.RoundingMode,
  value:
    | "0"
    | "5"
    | "-5"
    | "25"
    | "-35"
    | "9007199254740991"
    | "-9007199254740995"
    | "99999999999999999999999999999995"
    | "-99999999999999999999999999999985"
    | "50000000000000000000000000000000000000001",
  scale: -30 | -1 | 0 | 1 | 40,
  target: -31 | -2 | 0 | 1 | 39
) => {
  const self = BigDecimal.make(BigInt(value), scale)
  const rounded = BigDecimal.round(self, { mode, scale: target })
  const exact = Rational.toBigDecimal(Rational.fromBigDecimal(self), { mode, scale: target })
  check(BigDecimal.equals(rounded, exact), "both types round to the same value")
  check(
    BigDecimal.equals(BigDecimal.round(rounded, { mode, scale: target }), rounded),
    "rounding twice changes nothing"
  )
}
