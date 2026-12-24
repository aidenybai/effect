// `DateTime.startOf` "converts a DateTime to the start of the given part", so it is never after its input. When the
// clocks skip the first instant of the part, the result is after the input. `endOf` had the mirrored bug (#11345),
// fixed in `.changeset/datetime-endof-gap.md`.
import * as DateTime from "effect/DateTime"

let failed = false
for (
  const [input, timeZone, part] of [
    // St John's moved its clocks from 00:01 to 01:01 until 2011
    ["2006-04-02T03:45:00.000Z", "America/St_Johns", "hour"],
    ["2022-10-01T16:30:00.000Z", "Antarctica/Casey", "hour"],
    ["1919-03-31T04:45:00.000Z", "America/Toronto", "day"]
  ] as const
) {
  const self = DateTime.makeZonedUnsafe(input, { timeZone })
  const start = DateTime.startOf(self, part)
  console.log(`startOf(${DateTime.formatIsoZoned(self)}, "${part}") = ${DateTime.formatIsoZoned(start)}`)
  if (DateTime.isGreaterThan(start, self)) failed = true
}
process.exitCode = failed ? 1 : 0
