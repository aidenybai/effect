// @mutant internal/dateTime.ts :: Duration.millis(toEpochMillis(other) - toEpochMillis(self)) => Duration.millis(toEpochMillis(self) - toEpochMillis(other))
// @mutant internal/dateTime.ts :: bc ? 1 - year : year, => bc ? -year : year,
// @mutant internal/dateTime.ts :: ? Number(parts[6].value) => ? 0
// @mutant internal/dateTime.ts :: Math.floor(self.epochMilliseconds / 1000) => Math.trunc(self.epochMilliseconds / 1000)
// @mutant internal/dateTime.ts :: ? makeZonedFromAdjusted(self.epochMilliseconds, zone, options?.disambiguation ?? "compatible") => ? makeZonedProto(self.epochMilliseconds, zone)
// @mutant internal/dateTime.ts :: if (minutes === 60) { => if (minutes === 61) {
import * as DateTime from "effect/DateTime"
import * as Duration from "effect/Duration"
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"
import { forgetLastMatch } from "./Caches.ts"

forgetLastMatch()

const DAY = 86400000
/** The limits of the instants that fit in every time zone. */
const MIN = -8640000000000000 + 12 * 3600000
const MAX = 8640000000000000 - 14 * 3600000

const instants: ReadonlyArray<number> = [
  0,
  1,
  -1,
  -1001,
  Date.UTC(2024, 1, 29, 23, 59, 59, 999),
  // The two occurrences of 01:30 in New York, and the instants around the skipped hour
  Date.UTC(2025, 10, 2, 5, 30),
  Date.UTC(2025, 10, 2, 6, 30),
  Date.UTC(2025, 2, 9, 7),
  Date.UTC(2025, 2, 9, 7) - 1,
  // Years with more or less than four digits
  Date.UTC(10000, 0, 1),
  -62167219200000,
  -62167219200001,
  -62198755200000,
  MIN,
  MAX
]

const zoneNames = [
  "UTC",
  "America/New_York",
  "Asia/Kolkata",
  "Pacific/Apia",
  "Australia/Lord_Howe",
  "+00:00",
  "+05:30",
  "-03:30",
  "+14:00",
  "-12:00",
  "-00:01"
]
const zoneOf = (i: number) => Option.getOrThrow(DateTime.zoneFromString(zoneNames[i]))

const same = (self: DateTime.DateTime, that: DateTime.DateTime) =>
  Equal.equals(self, that) && Hash.hash(self) === Hash.hash(that) && DateTime.Equivalence(self, that)

const utcRoundTrips = (i: number) => {
  const self = DateTime.makeUnsafe(instants[i])
  check(self.epochMilliseconds === instants[i], "make keeps the instant")
  check(same(DateTime.makeUnsafe(DateTime.formatIso(self)), self), "make(formatIso(x)) = x")
  check(same(DateTime.makeUnsafe(DateTime.toPartsUtc(self)), self), "make(toPartsUtc(x)) = x")
  check(same(DateTime.makeUnsafe(DateTime.toDateUtc(self)), self), "make(toDateUtc(x)) = x")
  check(same(DateTime.setParts(self, DateTime.toParts(self)), self), "setParts(x, toParts(x)) = x")
  check(DateTime.makeUnsafe(self) === self, "make of a DateTime is the same")
  const seconds = DateTime.fromEpochSeconds(DateTime.toEpochSeconds(self))
  check(same(seconds, DateTime.startOf(self, "second")), "epoch seconds are the start of the second")
  const day = DateTime.makeUnsafe(DateTime.formatIsoDateUtc(self))
  check(same(day, DateTime.startOf(self, "day")), "make(formatIsoDateUtc(x)) is the start of the day")
  check(same(day, DateTime.removeTime(self)), "removeTime is the start of the day in UTC")
  forgetLastMatch()
}

const zonedRoundTrips = (i: number, z: number) => {
  const zone = zoneOf(z)
  check(DateTime.zoneToString(zone) === zoneNames[z], "zoneToString(zoneFromString(x)) = x")
  check(
    Equal.equals(Option.getOrThrow(DateTime.zoneFromString(DateTime.zoneToString(zone))), zone),
    "and the other way"
  )

  const self = DateTime.makeZonedUnsafe(instants[i], { timeZone: zone })
  check(self.epochMilliseconds === instants[i] && same(DateTime.toUtc(self), DateTime.makeUnsafe(instants[i])), "toUtc")
  check(same(DateTime.setZone(DateTime.toUtc(self), zone), self), "setZone(toUtc(x), zone(x)) = x")
  const offset = DateTime.zonedOffset(self)
  check(Math.abs(offset) < 24 * 60 * 60 * 1000, "a wall clock is less than a day from UTC")
  check(DateTime.toDate(self).getTime() === instants[i] + offset, "the wall clock is the instant and the offset")
  check(same(DateTime.setParts(self, DateTime.toParts(self)), self), "setParts(x, toParts(x)) = x")

  // The ISO format has the minutes of the offset, and not the seconds that zones had before standard time
  if (offset % 60000 === 0) {
    const text = DateTime.formatIsoZoned(self)
    check(
      same(Option.getOrThrow(DateTime.makeZonedFromString(text)), self),
      "makeZonedFromString(formatIsoZoned(x)) = x"
    )
    check(same(DateTime.makeUnsafe(DateTime.formatIsoOffset(self)), DateTime.toUtc(self)), "make(formatIsoOffset(x))")
  }
  check(
    DateTime.formatIsoDate(self) === DateTime.formatIsoDateUtc(DateTime.makeUnsafe(DateTime.toDate(self))),
    "formatIsoDate is the date of the wall clock"
  )
  forgetLastMatch()
}

/** The wall clock names the instant again, with the offset for the repeated hour. */
const wallClocks = (i: number, z: number) => {
  const zone = zoneOf(z)
  const self = DateTime.makeZonedUnsafe(instants[i], { timeZone: zone })
  const wall = DateTime.toDate(self)
  // The offsets a day before and after the wall clock have to be in the range of Date too
  if (Math.abs(wall.getTime()) > MAX - DAY) return
  const resolve = (disambiguation: DateTime.Disambiguation) =>
    DateTime.makeZonedUnsafe(wall, { timeZone: zone, adjustForTimeZone: true, disambiguation })
  const earlier = resolve("earlier")
  const later = resolve("later")
  check(same(earlier, self) || same(later, self), "one of the occurrences is the instant")
  check(DateTime.isLessThanOrEqualTo(earlier, later), "the earlier one isn't after the later one")
  check(same(resolve("compatible"), earlier), "a repeated wall clock is the earlier one by default")
  check(
    same(DateTime.setZone(DateTime.makeUnsafe(wall), zone, { adjustForTimeZone: true }), earlier),
    "setZone reads the wall clock in the same way"
  )
  check(DateTime.toDate(earlier).getTime() === wall.getTime(), "both have the wall clock")
  check(DateTime.toDate(later).getTime() === wall.getTime(), "both have the wall clock")
  forgetLastMatch()
}

const isATotalOrder = (i: number, j: number) => {
  const self = DateTime.makeUnsafe(instants[i])
  const that = DateTime.makeZonedUnsafe(instants[j], { timeZone: zoneOf(6) })
  const order = Math.sign(instants[i] - instants[j])
  check(DateTime.Order(self, that) === order || (order === 0 && DateTime.Order(self, that) === 0), "Order")
  check(DateTime.Equivalence(self, that) === (order === 0), "Equivalence is on the instants")
  check(DateTime.isLessThan(self, that) === (order < 0), "isLessThan")
  check(DateTime.isLessThanOrEqualTo(self, that) === (order <= 0), "isLessThanOrEqualTo")
  check(DateTime.isGreaterThan(self, that) === (order > 0), "isGreaterThan")
  check(DateTime.isGreaterThanOrEqualTo(self, that) === (order >= 0), "isGreaterThanOrEqualTo")
  check(DateTime.min(self, that).epochMilliseconds === Math.min(instants[i], instants[j]), "min")
  check(DateTime.max(self, that).epochMilliseconds === Math.max(instants[i], instants[j]), "max")
  const middle = DateTime.makeUnsafe(0)
  const range = { minimum: DateTime.min(self, that), maximum: DateTime.max(self, that) }
  const clamped = DateTime.clamp(middle, range)
  check(DateTime.between(clamped, range), "clamp is in the range")
  check(DateTime.between(middle, range) === (clamped === middle), "and keeps what is in the range")

  const distance = DateTime.distance(self, that)
  check(Duration.toMillis(distance) === instants[j] - instants[i], "distance is from self to other")
  check(DateTime.Equivalence(DateTime.addDuration(self, distance), that), "x + distance(x, y) = y")
  check(DateTime.Equivalence(DateTime.subtractDuration(that, distance), self), "y - distance(x, y) = x")
}

const amounts = [0, 1, -1, 25, -61, 1000]

const adds = (i: number, z: number, a: number) => {
  if (Math.abs(instants[i]) > MAX - 7000 * DAY) return
  const n = amounts[a]
  const self = DateTime.makeZonedUnsafe(instants[i], { timeZone: zoneOf(z) })
  // Units of time move the instant
  const sizes = { milliseconds: 1, seconds: 1000, minutes: 60000, hours: 3600000 } as const
  for (const unit of ["milliseconds", "seconds", "minutes", "hours"] as const) {
    const moved = DateTime.add(self, { [unit]: n })
    check(moved.epochMilliseconds === instants[i] + n * sizes[unit], `add ${unit}`)
    check(same(DateTime.subtract(moved, { [unit]: n }), self), `subtract ${unit}`)
    check(same(DateTime.addDuration(self, n * sizes[unit]), moved), `addDuration is the same as add ${unit}`)
  }
  // Units of the calendar move the wall clock, unless a change of offset skips it
  const wall = DateTime.toDate(self).getTime()
  const days = DateTime.add(self, { days: 7 * n })
  const moved = DateTime.toDate(days).getTime() - wall
  check(moved === 7 * n * DAY || (z === 1 && moved === 7 * n * DAY + 3600000), "add days")
  check(same(DateTime.add(self, { weeks: n }), days), "a week is 7 days")
  check(same(DateTime.add(self, { months: 12 * n }), DateTime.add(self, { years: n })), "a year is 12 months")
  check(
    same(DateTime.subtract(self, { days: n, months: n }), DateTime.add(self, { days: -n, months: -n })),
    "subtract is add of the opposite"
  )
  check(Equal.equals(days.zone, self.zone), "the zone stays")
}

/** With no change of the offset around the time (see Zones for the days that have one). */
const roundsToUnits = (i: number, z: number, unit: DateTime.DateTime.UnitSingular) => {
  if (Math.abs(instants[i]) > MAX - 400 * DAY) return
  const self = DateTime.makeZonedUnsafe(instants[i], { timeZone: zoneOf(z) })
  const start = DateTime.startOf(self, unit)
  const end = DateTime.endOf(self, unit)
  const nearest = DateTime.nearest(self, unit)
  check(DateTime.between(self, { minimum: start, maximum: end }), "start <= x <= end")
  check(same(DateTime.startOf(start, unit), start) && same(DateTime.endOf(end, unit), end), "twice is as once")
  check(same(DateTime.startOf(end, unit), start) && same(DateTime.endOf(start, unit), end), "of the same unit")
  const next = DateTime.addDuration(end, unit === "millisecond" ? 0 : 1)
  check(same(DateTime.startOf(next, unit), next), "the next unit starts after the end")
  check(same(nearest, start) || same(nearest, next), "nearest is the start or the next start")
  check(same(DateTime.nearest(start, unit), start), "the start is the nearest to itself")
}

const rejectsWhatIsNoTime = () => {
  for (const input of [NaN, Infinity, -Infinity, 8640000000000001, "2024-13-01", "2024-01-01T25:00:00Z"]) {
    check(Option.isNone(DateTime.make(input)), `isn't a time: ${input}`)
    check(Option.isNone(DateTime.makeZoned(input, { timeZone: "UTC" })), `isn't a time in a zone: ${input}`)
  }
  for (const instant of [MIN - 1, MAX + 1]) {
    check(Option.isSome(DateTime.make(instant)) && Option.isNone(DateTime.makeZoned(instant, { timeZone: 0 })), "range")
  }
  for (const zone of ["+", "+1", "GMT+", "+25:0"]) {
    check(Option.isNone(DateTime.zoneFromString(zone)), `isn't a zone: ${zone}`)
  }
  // An offset is rounded to minutes in text, up to the next hour
  check(DateTime.zoneToString(DateTime.zoneMakeOffset(3600000 - 1)) === "+01:00", "+00:59:59.999")
  check(DateTime.zoneToString(DateTime.zoneMakeOffset(1 - 3600000)) === "-01:00", "-00:59:59.999")
  forgetLastMatch()
}

// One case for each step, as tla-ts takes ten times as long for a law with as many values of its parameters.
const indexes = (values: ReadonlyArray<unknown>) => values.map((_, i) => i)
const cases: ReadonlyArray<() => void> = [
  rejectsWhatIsNoTime,
  ...indexes(instants).flatMap((i) => [
    () => utcRoundTrips(i),
    ...indexes(instants).map((j) => () => isATotalOrder(i, j)),
    ...indexes(zoneNames).flatMap((z) => [
      () => zonedRoundTrips(i, z),
      () => wallClocks(i, z),
      ...indexes(amounts).map((a) => () => adds(i, z, a))
    ]),
    ...[0, 2, 6, 7, 10].flatMap((z) =>
      (["millisecond", "second", "minute", "hour", "day", "week", "month", "year"] as const).map((unit) => () =>
        roundsToUnits(i, z, unit)
      )
    )
  ])
]

let count = 0

/** Checks the next case. */
export const next = () => {
  if (count >= cases.length) return
  cases[count]()
  count++
}
