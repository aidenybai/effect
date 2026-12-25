// @mutant internal/effect.ts :: export const isLogLevelGreaterThan = Order.isGreaterThan(LogLevelOrder) => export const isLogLevelGreaterThan = Order.isGreaterThanOrEqualTo(LogLevelOrder)
import * as Effect from "effect/Effect"
import * as LogLevel from "effect/LogLevel"
import * as References from "effect/References"
import { check } from "../../src/World.ts"

type Level = "All" | "Fatal" | "Error" | "Warn" | "Info" | "Debug" | "Trace" | "None"

/** From the least severe to the most severe, with the two ends that no message has. */
const severity: ReadonlyArray<Level> = ["All", "Trace", "Debug", "Info", "Warn", "Error", "Fatal", "None"]
const rank = (level: Level) => severity.indexOf(level)

/** The order is total, and it is the order of the severities. */
export const orderIsSeverity = (a: Level, b: Level, c: Level) => {
  const order = LogLevel.Order(a, b)
  check(order === Math.sign(rank(a) - rank(b)), "the order isn't the order of the severities")
  check(order === -LogLevel.Order(b, a) || order === 0, "the order isn't antisymmetric")
  check((order === 0) === LogLevel.Equivalence(a, b), "the order and the equivalence disagree")
  check(order > 0 || LogLevel.Order(b, c) > 0 || LogLevel.Order(a, c) <= 0, "the order isn't transitive")
  check(order === Math.sign(LogLevel.getOrdinal(a) - LogLevel.getOrdinal(b)), "the ordinals have another order")
}

export const comparisonsAgree = (a: Level, b: Level) => {
  const order = LogLevel.Order(a, b)
  check(LogLevel.isGreaterThan(a, b) === order > 0, "isGreaterThan")
  check(LogLevel.isGreaterThanOrEqualTo(a, b) === order >= 0, "isGreaterThanOrEqualTo")
  check(LogLevel.isLessThan(a, b) === order < 0, "isLessThan")
  check(LogLevel.isLessThanOrEqualTo(a, b) === order <= 0, "isLessThanOrEqualTo")
  check(LogLevel.isGreaterThan(b)(a) === LogLevel.isGreaterThan(a, b), "the pipeable form differs")
  check(LogLevel.values.filter((level) => level === a).length === 1, "values doesn't have each level once")
}

/** A level is enabled when it is at least the minimum level. */
export const enabledFromTheMinimum = (level: Level, minimum: Level) => {
  const enabled = Effect.runSync(
    LogLevel.isEnabled(level).pipe(Effect.provideService(References.MinimumLogLevel, minimum))
  )
  check(enabled === rank(level) >= rank(minimum), "the wrong levels are enabled")
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
