// @mutant Duration.ts :: return Hash.hash(roundMillisToNanos(this.value.millis)) => return Hash.hash(this.value.millis)
// @mutant Duration.ts :: const rounded = absolute / denominator + (absolute % denominator * bigint2 >= denominator ? bigint1 : bigint0) => const rounded = absolute / denominator + (absolute % denominator * bigint2 > denominator ? bigint1 : bigint0)
// @mutant Duration.ts :: fraction.toString().padStart(9, "0").replace(/0+$/, "") => fraction.toString().replace(/0+$/, "")
// @mutant Duration.ts :: const minutes = a % bigintNanosPerHour / bigintNanosPerMinute => const minutes = a % bigintNanosPerDay / bigintNanosPerMinute
import * as Duration from "effect/Duration"
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"
import { forgetLastMatch } from "./Caches.ts"

forgetLastMatch()

const DAY = BigInt(86400) * BigInt(10 ** 9)
/** Next to every unit, and on both sides of the integers that a double holds. */
const amounts: ReadonlyArray<bigint> = [
  BigInt(0),
  BigInt(1),
  BigInt(999_999),
  BigInt(1_000_000),
  BigInt(100_000_010),
  BigInt(999_999_999),
  BigInt(60_000_000_000),
  BigInt(3_600_000_000_000) - BigInt(1),
  DAY - BigInt(1),
  DAY,
  BigInt(8) * DAY + BigInt(3_723_004_005_006),
  BigInt(Number.MAX_SAFE_INTEGER),
  BigInt(Number.MAX_SAFE_INTEGER) + BigInt(2),
  BigInt(10) ** BigInt(30) + BigInt(7),
  BigInt(10) ** BigInt(400)
]
type Amount = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14

const MILLI = BigInt(1_000_000)
const magnitude = (n: bigint) => n < BigInt(0) ? -n : n
const same = (self: Duration.Duration, that: Duration.Duration) =>
  Equal.equals(self, that) && Duration.equals(self, that) && Hash.hash(self) === Hash.hash(that)

export const givesBackItsParts = (i: Amount, negative: boolean) => {
  const n = negative ? -amounts[i] : amounts[i]
  const self = Duration.nanos(n)
  check(Duration.toNanosUnsafe(self) === n, "toNanosUnsafe(nanos(n)) = n")

  const iso = Option.getOrThrow(Duration.formatIso(self))
  check(same(Option.getOrThrow(Duration.fromIso(iso)), self), "fromIso(formatIso(x)) = x")
  check(same(Duration.fromInputUnsafe(String(self) as Duration.Input), self), "fromInput(String(x)) = x")

  const [seconds, nanos] = Duration.toHrTime(self)
  check(Math.abs(nanos) < 1e9 && Math.sign(seconds) * Math.sign(nanos) >= 0, "both numbers of an hrtime have one sign")
  if (Number.isSafeInteger(seconds)) {
    check(same(Duration.fromInputUnsafe([seconds, nanos]), self), "fromInput(toHrTime(x)) = x")
  }

  const parts = Duration.parts(self)
  if (Number.isSafeInteger(parts.days)) {
    check(
      same(
        Duration.fromInputUnsafe({
          days: parts.days,
          hours: parts.hours,
          minutes: parts.minutes,
          seconds: parts.seconds,
          milliseconds: parts.millis,
          nanoseconds: parts.nanos
        }),
        self
      ),
      "the sum of the parts is the duration"
    )
  }
  check(
    Math.abs(parts.hours) < 24 && Math.abs(parts.minutes) < 60 && Math.abs(parts.seconds) < 60 &&
      Math.abs(parts.millis) < 1000 && Math.abs(parts.nanos) < 1e6,
    "each part is smaller than the next unit"
  )
  forgetLastMatch()
}

/** Milliseconds and nanoseconds are two forms of one value. */
export const hasOneValuePerNanosecond = (
  millis: 0 | 1 | -1 | 2147483647,
  times: 1 | 4194304,
  i: Amount,
  negative: boolean
) => {
  const amount = millis * times
  const self = Duration.millis(amount)
  const nanos = BigInt(amount) * MILLI
  check(same(self, Duration.nanos(nanos)), "millis(n) = nanos(n * 1000000), with one hash")
  const n = negative ? -amounts[i] : amounts[i]
  const that = Duration.nanos(n)
  const order = nanos < n ? -1 : nanos > n ? 1 : 0
  check(Duration.Order(self, that) === order, "the order is the one of the nanoseconds")
  check(Equal.equals(self, that) === (order === 0), "and so is equality")
  check(Duration.toNanosUnsafe(Duration.sum(self, that)) === nanos + n, "sum is exact")
  check(Duration.toNanosUnsafe(Duration.subtract(self, that)) === nanos - n, "subtract is exact")
  check(Duration.isNegative(self) === nanos < BigInt(0) && Duration.isPositive(self) === nanos > BigInt(0), "sign")
}

/**
 * The multipliers are `numerator / denominator`, exactly. The product stays below 2 ** 52: above it the doubles have no
 * halves, and a tie is rounded down (repros/bugs/data-duration-times-rounding.ts).
 */
export const timesRoundsTiesAway = (
  i: 0 | 1 | 2 | 3 | 5 | 9,
  negative: boolean,
  numerator: 1 | -1 | 3 | 5 | -7,
  denominator: 2 | 4 | 1024
) => {
  const n = negative ? -amounts[i] : amounts[i]
  const actual = Duration.toNanosUnsafe(Duration.times(Duration.nanos(n), numerator / denominator))
  const error = magnitude(actual * BigInt(denominator) - n * BigInt(numerator)) * BigInt(2)
  check(error <= BigInt(denominator), "times gives the nearest nanosecond")
  check(
    error < BigInt(denominator)
      || magnitude(actual * BigInt(denominator)) > magnitude(n * BigInt(numerator)),
    "and the one away from zero at a tie"
  )
}

/** Values that no double holds take the exact path. */
export const timesIsExactAboveDoubles = (i: 12 | 13, numerator: 1 | 3 | -5, denominator: 2 | 1024) => {
  const n = amounts[i]
  const actual = Duration.toNanosUnsafe(Duration.times(Duration.nanos(n), numerator / denominator))
  const error = magnitude(actual * BigInt(denominator) - n * BigInt(numerator)) * BigInt(2)
  check(error <= BigInt(denominator), "times gives the nearest nanosecond")
}

export const divideUndoesTimes = (i: Amount, by: 1 | -1 | 3 | 7 | 1000) => {
  const self = Duration.nanos(amounts[i])
  const product = Duration.times(self, by)
  check(same(Option.getOrThrow(Duration.divide(product, by)), self), "divide(times(x, n), n) = x")
  check(same(Duration.divideUnsafe(product, by), self), "divideUnsafe is divide")
  const quotient = Duration.toNanosUnsafe(Duration.divideUnsafe(self, by))
  check(magnitude(quotient * BigInt(by) - amounts[i]) < magnitude(BigInt(by)), "a quotient is off by less than 1 ns")
}

/** The texts and records of `Duration.Input`, with the nanoseconds that they write. */
const inputs: ReadonlyArray<readonly [input: Duration.Input, nanos: bigint]> = [
  ["1.5 seconds", BigInt(1_500_000_000)],
  ["-0.5 nanos", BigInt(-1)],
  ["0.49 nanos", BigInt(0)],
  ["-1.0005 micros", BigInt(-1001)],
  ["0.0000015 millis", BigInt(2)],
  ["-0.0000015 millis", BigInt(-2)],
  ["0.1 weeks", BigInt(60_480) * BigInt(10 ** 9)],
  ["9007199254740993 nanos", BigInt("9007199254740993")],
  ["9007199254740993 millis", BigInt("9007199254740993000000")],
  ["0.000000000000001 days", BigInt(0)],
  [-0, BigInt(0)],
  [1.0000005, BigInt(1_000_001)],
  [[1, -1], BigInt(999_999_999)],
  [[-1, -500], BigInt(-1_000_000_500)],
  [[9007199254740991, 1], BigInt("9007199254740991000000001")],
  [{ weeks: 1, days: -7, hours: 24, minutes: -1440, seconds: 1, milliseconds: -1000 }, BigInt(0)],
  [{ days: 104250, nanoseconds: 1 }, BigInt("9007200000000000001")],
  [{ microseconds: 1.5 }, BigInt(1500)]
]

export const readsInputs = () => {
  for (const [input, nanos] of inputs) {
    const actual = Duration.toNanosUnsafe(input)
    check(actual === nanos, `reads ${JSON.stringify(input)}`)
  }
  for (const input of ["", "1", "1 s", "1seconds", ".5 seconds", "+1 seconds", "NaN millis", "1 second ago"]) {
    check(Option.isNone(Duration.fromInput(input as Duration.Input)), `rejects ${JSON.stringify(input)}`)
  }
  for (const text of ["", "P", "PT", "P1DT", "PT1.5H1M", "P1.5D", "1D", "PT1S1M", "PT1.0000000001S", "P1Y", "--P1D"]) {
    check(Option.isNone(Duration.fromIso(text)), `isn't ISO: ${text}`)
  }
  for (const text of ["PT0.5M", "PT30S", "PT0,5M", "+PT30S", "P0DT30S"]) {
    check(same(Option.getOrThrow(Duration.fromIso(text)), Duration.seconds(30)), `30 seconds: ${text}`)
  }
  forgetLastMatch()
}

const factors = [0, -0, 1, -1.5, Infinity, -Infinity, NaN]

export const keepsInfinities = (negative: boolean, k: 0 | 1 | 2 | 3 | 4 | 5 | 6) => {
  const { infinity, negate, negativeInfinity, one, zero } = { ...Duration, one: Duration.seconds(1) }
  const self = negative ? negativeInfinity : infinity
  const factor = factors[k]
  const sign = (factor > 0 ? 1 : factor < 0 ? -1 : 0) * (negative ? -1 : 1)
  const expected = sign > 0 ? infinity : sign < 0 ? negativeInfinity : zero
  check(same(Duration.times(self, factor), expected), "times has the sign of the product")
  check(same(Duration.sum(self, one), self) && same(Duration.sum(one, self), self), "infinity absorbs finite values")
  check(same(Duration.sum(self, negate(self)), zero), "opposite infinities cancel out")
  check(Duration.Order(self, one) === (negative ? -1 : 1), "infinities are the ends of the order")
  check(!Duration.isFinite(self) && Option.isNone(Duration.toNanos(self)), "and have no nanoseconds")
  check(Option.isNone(Duration.formatIso(self)), "and no ISO text")
  check(same(Duration.fromInputUnsafe(Duration.format(self) as Duration.Input), self), "format gives them back")
  const bounds = { minimum: negativeInfinity, maximum: infinity }
  check(same(Duration.clamp(one, bounds), one) && Duration.between(self, bounds), "every duration is between them")
}

export const convertsUnits = (n: 0 | 1 | -1 | 5 | 1000 | 1000000) => {
  check(Duration.toSeconds(Duration.seconds(n)) === n, "seconds")
  check(Duration.toMinutes(Duration.minutes(n)) === n, "minutes")
  check(Duration.toHours(Duration.hours(n)) === n, "hours")
  check(Duration.toDays(Duration.days(n)) === n, "days")
  check(Duration.toWeeks(Duration.weeks(n)) === n, "weeks")
  check(Duration.toMicros(Duration.micros(BigInt(n))) === n, "micros")
  check(Duration.toMillis(Duration.nanos(BigInt(n) * MILLI)) === n, "millis")
  check(same(Duration.weeks(n), Duration.days(7 * n)), "a week has 7 days")
  check(same(Duration.days(n), Duration.hours(24 * n)), "a day has 24 hours")
  check(same(Duration.hours(n), Duration.minutes(60 * n)), "an hour has 60 minutes")
  check(same(Duration.minutes(n), Duration.seconds(60 * n)), "a minute has 60 seconds")
}
