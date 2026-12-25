// `Number.round` "returns the number rounded with the given precision". It multiplies by `10 ** precision`, rounds and
// divides again, which overflows, underflows or loses digits, so numbers that need no rounding change. #11419 fixed
// only integers at a positive precision.
import * as Number from "effect/Number"

let failed = false
for (
  const [self, precision, expected] of [
    [2.5, 308, 2.5],
    [100000, -5, 100000],
    [87518027.875, 12, 87518027.875],
    [123, -400, 0]
  ] as const
) {
  const actual = Number.round(self, precision)
  console.log(`round(${self}, ${precision}) = ${actual}, expected ${expected}`)
  if (actual !== expected) failed = true
}
process.exitCode = failed ? 1 : 0
