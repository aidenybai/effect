// `DateTime.nearest` "converts a DateTime to the nearest given part", and rounding stays in the same occurrence of a
// repeated hour (#10236, test "rounds within the repeated DST hour"). One millisecond before the clocks go back, the
// nearest second is one millisecond away, but the result is an hour later.
import * as DateTime from "effect/DateTime"

const zoned = (iso: string) => DateTime.makeZonedUnsafe(iso, { timeZone: "America/New_York" })

let failed = false
for (
  const [input, part, expected] of [
    ["2025-11-02T05:59:59.999Z", "second", "2025-11-02T06:00:00.000Z"],
    ["2025-11-02T05:40:00.000Z", "hour", "2025-11-02T06:00:00.000Z"]
  ] as const
) {
  const actual = DateTime.formatIso(DateTime.nearest(zoned(input), part))
  console.log(`nearest(${input}, "${part}") = ${actual}, expected ${expected}`)
  if (actual !== expected) failed = true
}
process.exitCode = failed ? 1 : 0
