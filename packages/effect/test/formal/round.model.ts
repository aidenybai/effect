import { round } from "effect/Number"

let tested = false
export let precisionUsed = 0
let actual = ""
export function roundFraction(precision: 307 | 308 | 309): void {
  precisionUsed = precision
  actual = String(round(2.5, precision))
  tested = true
}

export function increasingPrecisionPreservesExactFraction(): boolean {
  return !tested || actual === "2.5"
}
