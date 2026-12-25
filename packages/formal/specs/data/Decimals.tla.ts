// @mutant BigDecimal.ts :: return make(scale(self, that.scale).value - that.value, that.scale) => return make(scale(self, that.scale).value - that.value, self.scale)
// @mutant BigDecimal.ts :: return make(self.value * that.value, self.scale + that.scale) => return make(self.value * that.value, Math.max(self.scale, that.scale))
// @mutant BigDecimal.ts :: : compareBigInt(self.value * powerOfTen, that.value) => : compareBigInt(self.value, that.value * powerOfTen)
// @mutant BigDecimal.ts :: self.normalized = makeNormalized(BigInt(digits.slice(0, digits.length - zeros)), self.scale - zeros) => self.normalized = makeNormalized(BigInt(digits.slice(0, digits.length - zeros)), self.scale + zeros)
import * as BigDecimal from "effect/BigDecimal"
import { fillPowersOfTen } from "./Caches.ts"

fillPowersOfTen()

interface Decimal {
  readonly value: number
  readonly scale: number
}
type Call =
  | { readonly op: "none" }
  | {
    readonly op: "sum" | "subtract" | "multiply" | "compare" | "remainder"
    readonly self: Decimal
    readonly that: Decimal
  }
  | { readonly op: "negate" | "normalize"; readonly self: Decimal }
  | { readonly op: "scale"; readonly self: Decimal; readonly to: number }

const decimals: ReadonlyArray<Decimal> = [0, 1, -1, 5, 10, -12, 100, -120].flatMap((value) =>
  [0, 1, -1, 2, -2].map((scale) => ({ value, scale }))
)

const calls: ReadonlyArray<Call> = [
  { op: "none" },
  ...(["sum", "subtract", "multiply", "compare", "remainder"] as const).flatMap((op) =>
    decimals.flatMap((self) => decimals.filter((_, i) => i % 3 !== 1).map((that): Call => ({ op, self, that })))
  ),
  ...(["negate", "normalize"] as const).flatMap((op) => decimals.map((self): Call => ({ op, self }))),
  ...decimals.flatMap((self) => [0, 1, -1, 2, -2].map((to): Call => ({ op: "scale", self, to })))
]

const make = (decimal: Decimal) => BigDecimal.make(BigInt(decimal.value), decimal.scale)

const answerOf = (decimal: BigDecimal.BigDecimal) => ({
  decimal: { value: Number(decimal.value), scale: decimal.scale }
})

const run = (call: Call) => {
  switch (call.op) {
    case "none":
      return { none: true }
    case "sum":
      return answerOf(BigDecimal.sum(make(call.self), make(call.that)))
    case "subtract":
      return answerOf(BigDecimal.subtract(make(call.self), make(call.that)))
    case "multiply":
      return answerOf(BigDecimal.multiply(make(call.self), make(call.that)))
    case "compare":
      return { order: BigDecimal.Order(make(call.self), make(call.that)) }
    case "remainder": {
      const remainder = BigDecimal.remainder(make(call.self), make(call.that))
      return remainder._tag === "None" ? { none: true } : answerOf(remainder.value)
    }
    case "negate":
      return answerOf(BigDecimal.negate(make(call.self)))
    case "normalize":
      return answerOf(BigDecimal.normalize(make(call.self)))
    case "scale":
      return answerOf(BigDecimal.scale(make(call.self), call.to))
  }
}

let count = 0

/** Makes the next call. */
export const next = () => {
  if (count < calls.length - 1) count++
}

/** @refines ./Decimals.tla */
export const refinesDecimals = () => ({ call: calls[count], answer: run(calls[count]) })
