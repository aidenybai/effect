import * as BigDecimal from "effect/BigDecimal"

/**
 * What the source or the engine remembers between two calls is a part of the state of a model, and every state checks
 * all laws again. These functions leave one state.
 */

/** Fills the powers of ten that `BigDecimal` caches for comparisons. */
export const fillPowersOfTen = () => {
  for (let scale = 0; scale <= 100; scale++) {
    BigDecimal.equals(BigDecimal.make(BigInt(1), scale), BigDecimal.make(BigInt(1), 0))
  }
}

/** The constructor `RegExp` keeps the last match, as `RegExp.lastMatch`. */
export const forgetLastMatch = () => {
  ;/x/.test("x")
}
