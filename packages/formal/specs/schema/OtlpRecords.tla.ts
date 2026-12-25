// @heap 10000
// @mutant observability/OtlpTracer.ts :: if (!span.sampled) return => if (span === undefined) return
// @mutant observability/OtlpTracer.ts :: if (parentBased && Option.isSome(span.parent)) { => if (Option.isSome(span.parent)) {
// @mutant observability/OtlpTracer.ts :: } else if (Cause.hasInterruptsOnly(status.exit.cause)) { => } else if (Cause.hasInterrupts(status.exit.cause)) {
// @mutant observability/OtlpLogger.ts :: SEVERITY_NUMBER_WARN: 13, => SEVERITY_NUMBER_WARN: 14,
import * as Cause from "effect/Cause"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as LogLevel from "effect/LogLevel"
import * as OtlpLogger from "effect/observability/OtlpLogger"
import * as OtlpTracer from "effect/observability/OtlpTracer"
import * as Option from "effect/Option"
import * as References from "effect/References"
import * as Tracer from "effect/Tracer"
import { check } from "../../src/World.ts"
import { build } from "./otlpSignals.ts"

// Ids of spans are random, and the laws only read their form.
Math.random = () => 0.5

const resource = { serviceName: "model" }
const attributesOf = (record: any): Record<string, unknown> =>
  Object.fromEntries(record.attributes.map(({ key, value }: any) => [key, Object.values(value)[0]]))

const severities: Record<LogLevel.Severity, number> = { Trace: 1, Debug: 5, Info: 9, Warn: 13, Error: 17, Fatal: 21 }

/** tla-ts can't tell all stacks that V8 makes, and nothing here depends on one. */
const withStack = (error: Error) => Object.assign(error, { stack: `${error.name}: ${error.message}` })

type Failure = "none" | "error" | "defect" | "interrupt" | "both"

const causeOf = (failure: Failure): Cause.Cause<unknown> => {
  switch (failure) {
    case "none":
      return Cause.empty
    case "error":
      return Cause.fail(withStack(new TypeError("no")))
    case "defect":
      return Cause.die(withStack(new RangeError("no")))
    case "interrupt":
      return Cause.interrupt(1)
    case "both":
      return Cause.combine(Cause.interrupt(1), Cause.fail(withStack(new TypeError("no"))))
  }
}

/** One log call is one record, with its level, time, span, annotations and first error. */
export const logsBecomeRecords = (
  level: LogLevel.Severity,
  current: "none" | "open" | "external",
  failure: Failure,
  excludeLogSpans: boolean
) => {
  const signals = build(OtlpLogger.layer({ url: "http://localhost/v1/logs", resource, excludeLogSpans }))
  const cause = causeOf(failure)
  const log = Effect.logWithLevel(level)("a", ...(failure === "none" ? [] : [cause])).pipe(
    Effect.provideService(References.MinimumLogLevel, "All"),
    Effect.provideService(References.CurrentLogAnnotations, { k: true }),
    Effect.provideService(References.CurrentLogSpans, [["outer", 2]])
  )
  const parent = Tracer.externalSpan({ traceId: "ab", spanId: "cd" })
  signals.run(current === "none" ? log : Effect.provideService(log, Tracer.ParentSpan, parent))
  const { data, sent } = signals.flush()
  check(sent.length === 1 && sent[0].url === "http://localhost/v1/logs", `${sent.length} requests`)
  const records = data.logs[0].resourceLogs[0].scopeLogs[0].logRecords
  check(records.length === 1, `${records.length} records`)
  const [record] = records
  check(
    record.severityNumber === severities[level] && record.severityText === level,
    `severity ${record.severityNumber}`
  )
  check(record.timeUnixNano === "5000000" && record.observedTimeUnixNano === "5000000", `time ${record.timeUnixNano}`)
  check(record.body.stringValue === "a", "another body")
  const attributes = attributesOf(record)
  check(attributes.k === true, "the annotation is missing")
  check(attributes["effect.log_span.outer"] === (excludeLogSpans ? undefined : 3), "the log span is wrong")
  const type = {
    none: undefined,
    error: "TypeError",
    defect: "RangeError",
    interrupt: "InterruptError",
    both: "TypeError"
  }
  check(attributes["exception.type"] === type[failure], `the error is ${attributes["exception.type"]}`)
  const isInSpan = current !== "none"
  check(record.traceId === (isInSpan ? "ab".padStart(32, "0") : undefined), `the trace is ${record.traceId}`)
  check(record.spanId === (isInSpan ? "cd" : undefined), `the span is ${record.spanId}`)
}

const spanOptions = (parent: Option.Option<Tracer.AnySpan>, sampled: boolean) => ({
  name: "work",
  parent,
  annotations: Context.empty(),
  links: [],
  startTime: BigInt(3),
  kind: "server" as const,
  root: Option.isNone(parent),
  sampled
})

/** A span is sent once, when it first ends, with what it had then. */
export const spansAreSentOnce = (
  failure: Failure,
  kind: "root" | "child",
  late: "nothing" | "end" | "attribute" | "event" | "link",
  isSampled: boolean
) => {
  const signals = build(OtlpTracer.layer({ url: "http://localhost/v1/traces", resource }))
  const tracer = signals.run(Effect.service(Tracer.Tracer))
  const parent = Tracer.externalSpan({ traceId: "ab", spanId: "cd" })
  const span = tracer.span(spanOptions(kind === "root" ? Option.none() : Option.some(parent), isSampled))
  span.attribute("k", 1)
  span.event("event", BigInt(4), { e: "x" })
  span.addLinks([{ span: parent, attributes: { l: true } }])
  check(signals.flush().sent.length === 0, "sends an open span")
  span.end(BigInt(9), failure === "none" ? Exit.void : Exit.failCause(causeOf(failure)))
  if (late === "end") span.end(BigInt(10), Exit.die("late"))
  if (late === "attribute") span.attribute("late", 1)
  if (late === "event") span.event("late", BigInt(10))
  if (late === "link") span.addLinks([{ span: parent, attributes: {} }])
  const { data } = signals.flush()
  const spans = data.traces.flatMap((body) => body.resourceSpans[0].scopeSpans[0].spans)
  check(spans.length === (isSampled ? 1 : 0), `sends ${spans.length} spans`)
  if (!isSampled) return
  const [sent] = spans
  check(sent.startTimeUnixNano === "3" && sent.endTimeUnixNano === "9", `ends at ${sent.endTimeUnixNano}`)
  check(sent.name === "work" && sent.kind === 2, "another span")
  check(/^[0-9a-f]{16}$/.test(sent.spanId) && /^[0-9a-f]{32}$/.test(sent.traceId), "an id has another form")
  check(sent.parentSpanId === (kind === "child" ? "cd" : undefined), `the parent is ${sent.parentSpanId}`)
  if (kind === "child") check(sent.traceId === "ab".padStart(32, "0"), `the trace is ${sent.traceId}`)
  const attributes = attributesOf(sent)
  check(attributes.k === 1 && !("late" in attributes), "the attributes differ")
  check(
    attributes["effect.fiber.interrupted"] === (failure === "interrupt" ? true : undefined),
    "the interrupt differs"
  )
  const isError = failure !== "none" && failure !== "interrupt"
  check(sent.status.code === (isError ? 2 : 0), `the status is ${sent.status.code}`)
  check(sent.status.message === (isError ? "no" : undefined), `the message is ${sent.status.message}`)
  const names = sent.events.map((event: any) => event.name).join()
  check(names === (isError ? "event,exception" : "event"), `the events are ${names}`)
  check(sent.links.length === 1 && sent.links[0].spanId === "cd", `${sent.links.length} links`)
}

/** All spans of a trace get one decision, a larger ratio keeps what a smaller one keeps, and a sampler only drops. */
export const samplersDecideByTrace = (
  digit: "0" | "4" | "8" | "c" | "f",
  keeps: "none" | "quarter" | "half" | "all",
  parentBased: "default" | "yes" | "no",
  parentIs: "sampled" | "dropped",
  isSampled: boolean
) => {
  const ratio = { none: 0, quarter: 0.25, half: 0.5, all: 1 }[keeps]
  const sampler = { ratio, ...(parentBased === "default" ? {} : { parentBased: parentBased === "yes" }) }
  const tracer = build(OtlpTracer.layer({ url: "http://localhost/v1/traces", resource, sampler }))
    .run(Effect.service(Tracer.Tracer))
  const traceId = `${"0".repeat(18)}${digit}${"0".repeat(13)}`
  const parent = Tracer.externalSpan({ traceId, spanId: "cd", sampled: parentIs === "sampled" })
  const make = () => tracer.span(spanOptions(Option.some(parent), isSampled)).sampled
  const isKept = parentBased === "no"
    ? Number.parseInt(digit, 16) / 16 >= 1 - ratio && ratio > 0
    : parentIs === "sampled"
  check(make() === (isSampled && isKept), "the decision differs")
  check(make() === make(), "two spans of a trace differ")
}

/**
 * The laws only change counters of ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
