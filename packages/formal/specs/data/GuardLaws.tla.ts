// @mutant Predicate.ts :: isFunction(input.then) && isFunction(input.catch) => isFunction(input.then)
// @mutant Predicate.ts :: self.length >= n) => self.length > n)
// @mutant Predicate.ts :: typeof input === "object" && input !== null && !Array.isArray(input) => typeof input === "object" && input !== null
// @mutant internal/dateTime.ts :: parts.month - 1 => parts.month
// @mutant ByteSize.ts :: decimalBase ** BigInt(9) => decimalBase ** BigInt(8)
// @mutant UndefinedOr.ts :: if (self === undefined || that === undefined) return undefined => if (self === undefined) return undefined
import * as BigDecimal from "effect/BigDecimal"
import * as ByteSize from "effect/ByteSize"
import * as Combiner from "effect/Combiner"
import * as DateTime from "effect/DateTime"
import * as Duration from "effect/Duration"
import * as Equal from "effect/Equal"
import * as Option from "effect/Option"
import * as Predicate from "effect/Predicate"
import * as Rational from "effect/Rational"
import * as UndefinedOr from "effect/UndefinedOr"
import { check } from "../../src/World.ts"
import { forgetLastMatch } from "./Caches.ts"

forgetLastMatch()

const noop = () => {}
/** An object, or a function, with the methods of a promise. */
const thenable = (then: unknown, others: object = {}, self: object = {}): object =>
  Object.assign(self, Object.fromEntries(["then"].map((name) => [name, then])), others)
class Failure extends Error {}

/** One value of each kind, and the guards that take it, besides `isTruthy`. */
const kinds: ReadonlyArray<readonly [name: string, value: unknown, guards: string]> = [
  ["undefined", undefined, "isUndefined isNullish isNotNull"],
  ["null", null, "isNull isNullish isNotUndefined"],
  ["false", false, "isBoolean"],
  ["true", true, "isBoolean"],
  ["zero", 0, "isNumber isPropertyKey"],
  ["NaN", NaN, "isNumber isPropertyKey"],
  ["one", 1, "isNumber isPropertyKey"],
  ["bigint", BigInt(0), "isBigInt"],
  ["empty string", "", "isString isPropertyKey isIterable"],
  ["string", "a", "isString isPropertyKey isIterable"],
  ["symbol", Symbol.iterator, "isSymbol isPropertyKey"],
  ["function", noop, "isFunction isObjectKeyword"],
  ["array", [], "isObjectOrArray isObjectKeyword isIterable"],
  ["object", {}, "isObject"],
  ["object without prototype", Object.create(null), "isObject"],
  ["set", new Set(), "isObject isSet isIterable"],
  ["map", new Map(), "isObject isMap isIterable"],
  ["date", new Date(0), "isObject isDate"],
  ["invalid date", new Date(NaN), "isObject isDate"],
  ["regular expression", /a/, "isObject isRegExp"],
  ["bytes", new Uint8Array(1), "isObject isUint8Array isIterable"],
  ["other bytes", new Int8Array(1), "isObject isIterable"],
  ["error", new Error("a"), "isObject isError"],
  ["class of an error", new Failure("a"), "isObject isError"],
  ["promise", thenable(noop, { catch: noop }), "isObject isPromise isPromiseLike"],
  ["promise like", thenable(noop), "isObject isPromiseLike"],
  ["promise like with a value", thenable(noop, { catch: 1 }), "isObject isPromiseLike"],
  ["not a promise", thenable(1, { catch: noop }), "isObject"],
  [
    "function that is a promise",
    thenable(noop, { catch: noop }, () => {}),
    "isFunction isObjectKeyword isPromise isPromiseLike"
  ],
  ["iterable", { [Symbol.iterator]: noop }, "isObject isIterable"],
  ["BigDecimal", BigDecimal.make(BigInt(1), 0), "isObject"],
  ["Rational", Rational.makeUnsafe(BigInt(1), BigInt(2)), "isObject"],
  ["Duration", Duration.zero, "isObject"],
  ["Utc", DateTime.makeUnsafe(0), "isObject"],
  ["Zoned", DateTime.setZone(DateTime.makeUnsafe(0), DateTime.zoneMakeOffset(0)), "isObject"],
  ["offset", DateTime.zoneMakeOffset(0), "isObject"],
  ["named zone", DateTime.zoneMakeNamedUnsafe("UTC"), "isObject"]
]
const guards = [
  "isUndefined",
  "isNotUndefined",
  "isNull",
  "isNotNull",
  "isNullish",
  "isNotNullish",
  "isBoolean",
  "isNumber",
  "isBigInt",
  "isString",
  "isSymbol",
  "isPropertyKey",
  "isFunction",
  "isObject",
  "isReadonlyObject",
  "isObjectOrArray",
  "isObjectKeyword",
  "isSet",
  "isMap",
  "isDate",
  "isRegExp",
  "isUint8Array",
  "isError",
  "isIterable",
  "isPromise",
  "isPromiseLike",
  "isNever",
  "isUnknown"
] as const

const forPredicates = { ...Predicate }

const taken = (list: string): ReadonlySet<string> => {
  const names = new Set([...list.split(" "), "isUnknown"])
  if (names.has("isObject")) names.add("isReadonlyObject").add("isObjectOrArray").add("isObjectKeyword")
  if (!names.has("isNullish")) names.add("isNotUndefined").add("isNotNull").add("isNotNullish")
  return names
}

const guardsAre = ([name, value, list]: typeof kinds[number]) => () => {
  const names = taken(list)
  for (const guard of guards) check(forPredicates[guard](value) === names.has(guard), `${guard} of ${name}`)
  check(Predicate.isTruthy(value) === Boolean(value), `isTruthy of ${name}`)
  check(BigDecimal.isBigDecimal(value) === (name === "BigDecimal"), `isBigDecimal of ${name}`)
  check(Rational.isRational(value) === (name === "Rational"), `isRational of ${name}`)
  check(Duration.isDuration(value) === (name === "Duration"), `isDuration of ${name}`)
  check(ByteSize.isByteSize(value) === (name === "bigint"), `isByteSize of ${name}`)
  check(DateTime.isDateTime(value) === (name === "Utc" || name === "Zoned"), `isDateTime of ${name}`)
  check(DateTime.isTimeZone(value) === (name === "offset" || name === "named zone"), `isTimeZone of ${name}`)
  check(DateTime.isTimeZoneOffset(value) === (name === "offset"), `isTimeZoneOffset of ${name}`)
  check(DateTime.isTimeZoneNamed(value) === (name === "named zone"), `isTimeZoneNamed of ${name}`)
}

const lengths = () => {
  for (const list of [[], [1], [1, 2], [1, 2, 3]]) {
    for (const n of [0, 1, 2, 3]) {
      check(Predicate.isTupleOf(list, n) === (list.length === n), "isTupleOf")
      check(Predicate.isTupleOf(n)(list) === (list.length === n), "isTupleOf, piped")
      check(Predicate.isTupleOfAtLeast(list, n) === list.length >= n, "isTupleOfAtLeast")
      check(Predicate.isTupleOfAtLeast(n)(list) === list.length >= n, "isTupleOfAtLeast, piped")
    }
  }
  const isLong = Predicate.mapInput((n: number) => n > 1, (text: string) => text.length)
  check(isLong("ab") && !isLong("a"), "mapInput asks about the result of the function")
}

const throws = (f: () => unknown): unknown => {
  try {
    f()
  } catch (error) {
    return error
  }
}

const undefinedOr = () => {
  const sum = Combiner.make<number>((self, that) => self + that)
  const failFast = UndefinedOr.makeCombinerFailFast(sum)
  for (const self of [undefined, 0, 1]) {
    check(
      throws(() => UndefinedOr.getOrThrowWith(self, () => "none")) === (self === undefined ? "none" : undefined),
      "throws"
    )
    check((throws(() => UndefinedOr.getOrThrow(self)) instanceof Error) === (self === undefined), "getOrThrow")
    if (self !== undefined) check(UndefinedOr.getOrThrow(self) === self, "getOrThrow gives the value")
    for (const that of [undefined, 0, 1]) {
      const both = self === undefined || that === undefined ? undefined : self + that
      check(failFast.combine(self, that) === both, "makeCombinerFailFast needs both")
    }
  }
  const half = UndefinedOr.liftThrowable((n: number) => {
    if (n % 2 !== 0) throw new Error("odd")
    return n / 2
  })
  check(half(4) === 2 && half(3) === undefined, "liftThrowable gives undefined where the function throws")
}

const powers: ReadonlyArray<readonly [(value: number | bigint) => ByteSize.ByteSize, base: number, exponent: number]> =
  [
    [ByteSize.bytes, 1000, 0],
    [ByteSize.kilobytes, 1000, 1],
    [ByteSize.megabytes, 1000, 2],
    [ByteSize.gigabytes, 1000, 3],
    [ByteSize.terabytes, 1000, 4],
    [ByteSize.petabytes, 1000, 5],
    [ByteSize.exabytes, 1000, 6],
    [ByteSize.zettabytes, 1000, 7],
    [ByteSize.yottabytes, 1000, 8],
    [ByteSize.ronnabytes, 1000, 9],
    [ByteSize.quettabytes, 1000, 10],
    [ByteSize.kibibytes, 1024, 1],
    [ByteSize.mebibytes, 1024, 2],
    [ByteSize.gibibytes, 1024, 3],
    [ByteSize.tebibytes, 1024, 4],
    [ByteSize.pebibytes, 1024, 5],
    [ByteSize.exbibytes, 1024, 6],
    [ByteSize.zebibytes, 1024, 7],
    [ByteSize.yobibytes, 1024, 8]
  ]
const byteUnits = () => {
  for (const [make, base, exponent] of powers) {
    const factor = BigInt(base) ** BigInt(exponent)
    check(ByteSize.toBigInt(make(BigInt(3))) === BigInt(3) * factor, `3 units of ${base}^${exponent}`)
    const isSafe = BigInt(3) * factor <= BigInt(Number.MAX_SAFE_INTEGER)
    const error = throws(() => check(ByteSize.toBigInt(make(3)) === BigInt(3) * factor, "the same from a number"))
    check((error === undefined) === isSafe, `a number gives at most the largest safe integer, ${base}^${exponent}`)
    check(throws(() => make(BigInt(-1))) instanceof Error, "there is no negative size")
  }
}

const utc = DateTime.makeUnsafe(Date.UTC(2024, 1, 29, 23, 30, 15, 250))
const kolkata = DateTime.setZone(utc, DateTime.zoneMakeOffset(5.5 * 3600000))
const newYork = DateTime.setZone(utc, DateTime.zoneMakeNamedUnsafe("America/New_York"))
const partNames = ["year", "month", "day", "hour", "minute", "second", "millisecond", "weekDay"] as const

const partsAre = (self: DateTime.DateTime, shift: number) => () => {
  const wall = new Date(self.epochMilliseconds + shift)
  check(DateTime.withDate(self, (date) => date.getTime()) === wall.getTime(), "withDate gives the time on the wall")
  check(
    DateTime.withDateUtc(self, (date) => date.getTime()) === self.epochMilliseconds,
    "withDateUtc gives the instant"
  )
  check(DateTime.toEpochMillis(self) === self.epochMilliseconds, "toEpochMillis")
  for (const name of partNames) {
    check(DateTime.getPart(self, name) === DateTime.toParts(self)[name], `getPart ${name}`)
    check(DateTime.getPartUtc(self, name) === DateTime.toPartsUtc(self)[name], `getPartUtc ${name}`)
    check(
      Equal.equals(DateTime.setParts(self, { [name]: DateTime.getPart(self, name) }), self),
      `setting ${name} to itself`
    )
    check(
      Equal.equals(DateTime.setPartsUtc(self, { [name]: DateTime.getPartUtc(self, name) }), self),
      `setting ${name} to itself in UTC`
    )
  }
  const next = { year: 2023, month: 12, day: 31, hour: 1, minute: 2, second: 3, millisecond: 4 }
  const set = DateTime.setParts(self, next)
  const setUtc = DateTime.setPartsUtc(self, next)
  for (const name of partNames) {
    if (name === "weekDay") continue
    check(DateTime.getPart(set, name) === next[name], `setParts sets ${name}`)
    check(DateTime.getPartUtc(setUtc, name) === next[name], `setPartsUtc sets ${name}`)
  }
  for (const weekDay of [0, 1, 2, 3, 4, 5, 6] as const) {
    const moved = DateTime.setParts(self, { weekDay })
    check(DateTime.getPart(moved, "weekDay") === weekDay, "setParts sets the day of the week")
    check(Math.abs(moved.epochMilliseconds - self.epochMilliseconds) < 7 * 86400000, "in the same week")
  }
  check(
    Equal.equals(DateTime.mutate(self, (date) => date.setUTCMinutes(5)), DateTime.setParts(self, { minute: 5 })),
    "mutate changes the time on the wall"
  )
  check(
    Equal.equals(DateTime.mutateUtc(self, (date) => date.setUTCHours(5)), DateTime.setPartsUtc(self, { hour: 5 })),
    "mutateUtc changes the time in UTC"
  )
  const later = DateTime.mapEpochMillis(self, (millis) => millis + 10)
  check(Equal.equals(later, DateTime.add(self, { milliseconds: 10 })), "mapEpochMillis")
  check(
    DateTime.isZoned(later) === DateTime.isZoned(self) && DateTime.isUtc(later) === DateTime.isUtc(self),
    "keeps the zone"
  )
  const kind = DateTime.match(self, { onUtc: () => "utc", onZoned: () => "zoned" })
  check(kind === (DateTime.isUtc(self) ? "utc" : "zoned"), "match")
  check(Equal.equals(DateTime.fromDateUnsafe(DateTime.toDateUtc(self)), DateTime.toUtc(self)), "from and to a Date")
}

const zones = () => {
  check(
    DateTime.zonedOffsetIso(kolkata) === "+05:30" && DateTime.zonedOffsetIso(newYork) === "-05:00",
    "zonedOffsetIso"
  )
  check(Equal.equals(DateTime.setZoneOffset(utc, 5.5 * 3600000), kolkata), "setZoneOffset")
  check(Equal.equals(DateTime.setZoneNamedUnsafe(utc, "America/New_York"), newYork), "setZoneNamedUnsafe")
  check(Equal.equals(DateTime.setZoneNamed(utc, "America/New_York"), Option.some(newYork)), "setZoneNamed")
  check(Equal.equals(DateTime.zoneMakeNamed("UTC"), Option.some(DateTime.zoneMakeNamedUnsafe("UTC"))), "zoneMakeNamed")
}

const durations = () => {
  const values = [Duration.millis(2), Duration.nanos(BigInt(3)), Duration.infinity, Duration.negativeInfinity]
  const tags = values.map((value) =>
    Duration.match(value, {
      onMillis: (millis) => `${millis} ms`,
      onNanos: (nanos) => `${nanos} ns`,
      onInfinity: () => "infinity",
      onNegativeInfinity: () => "-infinity"
    })
  )
  check(tags.join() === "2 ms,3 ns,infinity,-infinity", "match gives the unit that holds the value")
  for (const self of values) {
    for (const that of values) {
      const pair = Duration.matchPair(self, that, {
        onMillis: (a, b) => a === Duration.toMillis(self) && b === Duration.toMillis(that),
        onNanos: (a, b) => a === Duration.toNanosUnsafe(self) && b === Duration.toNanosUnsafe(that),
        onInfinity: (a, b) => a === self && b === that && !(Duration.isFinite(a) && Duration.isFinite(b))
      })
      check(pair, "matchPair gives both values in one unit")
    }
    check(!Duration.isZero(self), "isZero")
  }
  check(Duration.isZero(Duration.zero) && Duration.isZero(Duration.nanos(BigInt(0))), "isZero of both kinds")
}

const cases: ReadonlyArray<() => void> = [
  ...kinds.map(guardsAre),
  lengths,
  undefinedOr,
  byteUnits,
  partsAre(utc, 0),
  partsAre(kolkata, 5.5 * 3600000),
  partsAre(newYork, -5 * 3600000),
  zones,
  durations
]

let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
