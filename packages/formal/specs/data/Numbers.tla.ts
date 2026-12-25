// @mutant Number.ts :: Math.round(self * factor) / factor => Math.floor(self * factor) / factor
// @mutant Number.ts :: const exponent = Math.min(selfExponent, divisorExponent) => const exponent = selfExponent
// @mutant Number.ts :: return Math.max(nextPow < n ? nextPow * 2 : nextPow, 2) => return Math.max(nextPow, 1)
import * as Num from "effect/Number"

type Call =
  | { readonly op: "none" }
  | { readonly op: "round"; readonly self: number; readonly precision: number }
  | {
    readonly op: "remainder"
    readonly self: number
    readonly exponent: number
    readonly divisor: number
    readonly divisorExponent: number
  }
  | { readonly op: "nextPow2"; readonly self: number }

const magnitudes = [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 20, 36, 100, 1000, 4095, 4096, 4097, 100001]
const signed = (ns: ReadonlyArray<number>) => [...ns, ...ns.filter((n) => n !== 0).map((n) => -n)]
const exponents = [0, 1, 3]

const calls: ReadonlyArray<Call> = [
  { op: "none" },
  ...signed(magnitudes).flatMap((self) => [0, 1, 2, 3].map((precision): Call => ({ op: "round", self, precision }))),
  ...signed(magnitudes).flatMap((self) =>
    signed([1, 2, 3, 7, 10, 25, 128]).flatMap((divisor) =>
      exponents.flatMap((exponent) =>
        exponents.map((divisorExponent): Call => ({ op: "remainder", self, exponent, divisor, divisorExponent }))
      )
    )
  ),
  ...magnitudes.map((self): Call => ({ op: "nextPow2", self }))
]

const decimal = (units: number, places: number) => Number(`${units}e-${places}`)
/** The integer that `value` is, in units of `10 ** -places`. */
const unitsOf = (value: number, places: number) => {
  const units = Math.round(value * 10 ** places) + 0
  return decimal(units, places) === value ? { units } : { value: String(value) }
}

const run = (call: Call) => {
  switch (call.op) {
    case "none":
      return { none: true }
    case "round":
      return unitsOf(Num.round(call.self / 8, call.precision), call.precision)
    case "remainder":
      return unitsOf(
        Num.remainder(decimal(call.self, call.exponent), decimal(call.divisor, call.divisorExponent)),
        Math.max(call.exponent, call.divisorExponent)
      )
    case "nextPow2":
      return { power: Num.nextPow2(call.self) }
  }
}

let count = 0

/** Makes the next call. */
export const next = () => {
  if (count < calls.length - 1) count++
}

/** @refines ./Numbers.tla */
export const refinesNumbers = () => ({ call: calls[count], answer: run(calls[count]) })
