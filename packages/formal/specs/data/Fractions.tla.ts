// @mutant Rational.ts :: return canonical(t / e, (d1 / g) * (d2 / e)) => return canonical(t, (d1 / g) * d2)
// @mutant Rational.ts :: return canonical((n1 / g1) * (n2 / g2), (d1 / g2) * (d2 / g1)) => return canonical(n1 * n2, d1 * d2)
// @mutant Rational.ts :: ? multiplyCoprime(self.numerator, self.denominator, -that.denominator, -that.numerator) => ? multiplyCoprime(self.numerator, self.denominator, that.denominator, that.numerator)
// @mutant Rational.ts :: numerator < bigint0 ? canonical(-denominator, -numerator) => false ? canonical(-denominator, -numerator)
import * as Option from "effect/Option"
import * as Rational from "effect/Rational"

interface Fraction {
  readonly n: number
  readonly d: number
}
type Call =
  | { readonly op: "none" }
  | { readonly op: "make"; readonly numerator: number; readonly denominator: number }
  | {
    readonly op: "sum" | "subtract" | "multiply" | "divide" | "compare"
    readonly self: Fraction
    readonly that: Fraction
  }
  | { readonly op: "power" | "inverse"; readonly self: Fraction; readonly exponent: number }
  | { readonly op: "negate"; readonly self: Fraction }

const integers = [0, 1, -1, 2, -2, 3, 4, -6, 9, -10]
const fractions: ReadonlyArray<Fraction> = [
  [0, 1],
  [1, 1],
  [-1, 1],
  [6, 1],
  [1, 2],
  [-3, 2],
  [2, 3],
  [-4, 3],
  [1, 4],
  [-9, 4],
  [1, 6],
  [-1, 6],
  [4, 9],
  [-10, 9],
  [3, 10],
  [-9, 10]
].map(([n, d]) => ({ n, d }))

const calls: ReadonlyArray<Call> = [
  { op: "none" },
  ...integers.flatMap((numerator) =>
    integers.slice(1).map((denominator): Call => ({ op: "make", numerator, denominator }))
  ),
  ...(["sum", "subtract", "multiply", "divide", "compare"] as const).flatMap((op) =>
    fractions.flatMap((self) => fractions.map((that): Call => ({ op, self, that })))
  ),
  ...(["power", "inverse"] as const).flatMap((op) =>
    fractions.flatMap((self) => [1, 2, 3].map((exponent): Call => ({ op, self, exponent })))
  ),
  ...fractions.map((self): Call => ({ op: "negate", self }))
]

const make = (fraction: Fraction) => Rational.makeUnsafe(BigInt(fraction.n), BigInt(fraction.d))

const answerOf = (self: Rational.Rational) => ({
  fraction: { n: Number(self.numerator), d: Number(self.denominator) }
})
const answerOfOption = (self: Option.Option<Rational.Rational>) =>
  Option.isNone(self) ? { none: true } : answerOf(self.value)

const run = (call: Call) => {
  switch (call.op) {
    case "none":
      return { none: true }
    case "make":
      return answerOfOption(Rational.make(BigInt(call.numerator), BigInt(call.denominator)))
    case "sum":
      return answerOf(Rational.sum(make(call.self), make(call.that)))
    case "subtract":
      return answerOf(Rational.subtract(make(call.self), make(call.that)))
    case "multiply":
      return answerOf(Rational.multiply(make(call.self), make(call.that)))
    case "divide":
      return answerOfOption(Rational.divide(make(call.self), make(call.that)))
    case "compare":
      return { order: Rational.Order(make(call.self), make(call.that)) }
    case "power":
      return answerOfOption(Rational.pow(make(call.self), call.exponent))
    case "inverse":
      return answerOfOption(Rational.pow(make(call.self), -call.exponent))
    case "negate":
      return answerOf(Rational.negate(make(call.self)))
  }
}

let count = 0

/** Makes the next call. */
export const next = () => {
  if (count < calls.length - 1) count++
}

/** @refines ./Fractions.tla */
export const refinesFractions = () => ({ call: calls[count], answer: run(calls[count]) })
