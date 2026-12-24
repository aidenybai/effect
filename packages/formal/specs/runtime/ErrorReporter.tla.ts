// @mutant ErrorReporter.ts :: if (reported.has(original)) continue => void 0
// @mutant ErrorReporter.ts :: if (reason._tag === "Interrupt") continue => if (reason._tag === "Interrupt") break
// @mutant ErrorReporter.ts :: if (isIgnored(original)) continue => void 0
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as ErrorReporter from "effect/ErrorReporter"
import { check, World } from "../../src/World.ts"

/** Each law runs once: every run takes new fiber ids, so repeated runs would never close the state space. */
let isDone = false

type Kind = "plain" | "ignored" | "severe" | "invalid" | "text" | "interrupt"

interface Report {
  readonly severity: string
  readonly attributes: unknown
}

const attributes = { key: "value" }

const makeReason = (kind: Kind, isDefect: boolean): Cause.Reason<unknown> => {
  if (kind === "interrupt") return Cause.interrupt(1).reasons[0]
  const error = kind === "text" ? "text" : {
    message: kind,
    ...(kind === "ignored" ? { [ErrorReporter.ignore]: true } : {}),
    ...(kind === "severe" ? { [ErrorReporter.severity]: "Fatal", [ErrorReporter.attributes]: attributes } : {}),
    ...(kind === "invalid" ? { [ErrorReporter.severity]: "Loud" } : {})
  }
  return (isDefect ? Cause.die(error) : Cause.fail(error)).reasons[0]
}

const collect = (causes: ReadonlyArray<Cause.Cause<unknown>>, count: 1 | 2) => {
  let reports: ReadonlyArray<Report> = []
  const reporters = Array.from({ length: count }, () =>
    ErrorReporter.make((report) => {
      reports = [...reports, report]
    }))
  new World().sync(
    Effect.forEach(causes, ErrorReporter.report).pipe(
      Effect.provideService(ErrorReporter.CurrentErrorReporters, new Set(reporters))
    )
  )
  return reports
}

const isReported = (kind: Kind) => kind !== "ignored" && kind !== "interrupt"

/** Every reporter gets each error of a cause, but no interrupt and no ignored error. */
export const reportsErrors = (first: Kind, second: Kind, isDefect: boolean, count: 1 | 2) => {
  if (isDone) return
  isDone = true
  const cause = Cause.fromReasons([makeReason(first, isDefect), makeReason(second, !isDefect)])
  const expected = [first, second].filter(isReported)
  const reports = collect([cause], count)
  check(reports.length === count * expected.length, "every error is reported to everybody")
  expected.forEach((kind, index) => {
    check(reports[index].severity === (kind === "severe" ? "Fatal" : "Info"), "the severity is the valid one or Info")
    check(kind !== "severe" || reports[index].attributes === attributes, "the attributes are those of the error")
  })
}

/** An error counts once, in the same cause or in another one. */
export const reportsOnce = (kind: Kind, isSameCause: boolean) => {
  if (isDone) return
  isDone = true
  const cause = Cause.fromReasons([makeReason(kind, false)])
  const other = isSameCause ? cause : Cause.fromReasons([...cause.reasons, ...cause.reasons])
  const expected = !isReported(kind) ? 0 : kind === "text" && !isSameCause ? 3 : 1
  check(collect([cause, other, cause], 1).length === expected, "an error object is reported once")
}
