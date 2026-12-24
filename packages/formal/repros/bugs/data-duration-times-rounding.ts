// `Duration.times` says "Fractional multipliers on nanosecond-backed durations round the result to the nearest
// nanosecond, with ties rounding away from zero". 4503599627370499 * 1.5 is exactly 6755399441055748.5, but the
// result is rounded down: the fast path multiplies as doubles, which have no halves above 2^52.
import * as Duration from "effect/Duration"

const actual = Duration.toNanosUnsafe(Duration.times(Duration.nanos(BigInt("4503599627370499")), 1.5))
const expected = BigInt("6755399441055749")
console.log(`times(4503599627370499 nanos, 1.5) = ${actual}, expected ${expected} (exactly 6755399441055748.5)`)
process.exitCode = actual === expected ? 0 : 1
