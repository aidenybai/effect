// @mutant Logger.ts :: const textOnly = /^[^\s"=]*$/ => const textOnly = /^[^\s=]*$/
// @mutant Logger.ts :: InternalRecord.assignProperty(spansObj, label, now - timestamp) => InternalRecord.assignProperty(spansObj, label, timestamp)
// @mutant Logger.ts :: return console.warn(output) => return console.log(output)
// @mutant internal/effect.ts :: span._tag === "ExternalSpan" || span.status._tag === "Ended" => span._tag === "ExternalSpan"
import * as Cause from "effect/Cause"
import * as Console from "effect/Console"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import type * as Layer from "effect/Layer"
import * as Logger from "effect/Logger"
import type * as LogLevel from "effect/LogLevel"
import * as References from "effect/References"
import * as Tracer from "effect/Tracer"
import { check, World } from "../../src/World.ts"

type Piece = "" | "a" | "\"" | "\\" | " " | "=" | "\n"

const world = new World()
world.now = 5

/** What the loggers return for one log call. */
const outputsOf = (
  loggers: ReadonlyArray<Logger.Logger<unknown, any>>,
  messages: ReadonlyArray<unknown>,
  annotations: Record<string, unknown> = {},
  spans: ReadonlyArray<[label: string, timestamp: number]> = [],
  level: LogLevel.Severity = "Info"
): ReadonlyArray<any> => {
  const outputs: Array<any> = []
  const capturing = loggers.map((logger) =>
    Logger.map(logger, (output) => {
      outputs.push(output)
    })
  )
  world.sync(
    Effect.logWithLevel(level)(...messages).pipe(
      Effect.provideService(References.MinimumLogLevel, "All"),
      Effect.provideService(References.CurrentLogAnnotations, annotations),
      Effect.provideService(References.CurrentLogSpans, spans),
      Effect.provideService(Logger.CurrentLoggers, new Set(capturing))
    )
  )
  return outputs
}

/** Reads logfmt: a value is a JSON string when it begins with a quote, and goes on to the next space otherwise. */
const readLogFmt = (line: string): ReadonlyArray<readonly [label: string, value: string]> => {
  const entries: Array<readonly [string, string]> = []
  let index = 0
  while (index < line.length) {
    const equals = line.indexOf("=", index)
    check(equals !== -1, `can't read ${line}`)
    const label = line.slice(index, equals)
    let end = equals + 1
    if (line[end] === "\"") {
      end++
      while (end < line.length && line[end] !== "\"") end += line[end] === "\\" ? 2 : 1
      end++
    } else {
      while (end < line.length && line[end] !== " ") end++
    }
    const text = line.slice(equals + 1, end)
    entries.push([label, text.startsWith("\"") ? JSON.parse(text) : text])
    index = end + 1
  }
  return entries
}

/** A line of logfmt gives back the level, each message, each span and each annotation, in this order. */
export const logFmtReadsBack = (a: Piece, b: Piece, label: "k" | "k k" | "k=") => {
  const messages = [a + b, b]
  const [line] = outputsOf([Logger.formatLogFmt], messages, { [label]: b + a }, [[label, 2]])
  check(!line.includes("\n"), `${JSON.stringify(line)} is more than one line`)
  const entries = readLogFmt(line)
  const key = label.replace(/[ =]/, "_")
  const expected = [
    ["timestamp", "1970-01-01T00:00:00.005Z"],
    ["level", "INFO"],
    ["message", a + b],
    ["message", b],
    [key, "3ms"],
    [key, b + a]
  ]
  check(
    JSON.stringify(entries.filter(([name]) => name !== "fiber")) === JSON.stringify(expected),
    `${JSON.stringify(line)} reads as ${JSON.stringify(entries)}`
  )
}

type Message = "text" | "number" | "object" | "none" | "two"

const messageOf: Record<Message, ReadonlyArray<unknown>> = {
  text: ["a\nb"],
  number: [1],
  object: [{ a: [1, "x"] }],
  none: [],
  two: ["a", { b: null }]
}

/** The structured output has every part of the log call, and the JSON output is its text on one line. */
export const structuredOutputsAgree = (
  message: Message,
  annotation: "none" | "text" | "__proto__",
  spans: 0 | 1 | 2,
  level: LogLevel.Severity
) => {
  const annotations = annotation === "none"
    ? {}
    : Object.fromEntries([[annotation === "text" ? "k" : annotation, { deep: ["x"] }]])
  const list: ReadonlyArray<[string, number]> = [["outer", 0], ["inner", 4]]
  const [structured, json] = outputsOf(
    [Logger.formatStructured, Logger.formatJson],
    messageOf[message],
    annotations,
    list.slice(0, spans),
    level
  )
  const messages = messageOf[message]
  const expected = JSON.stringify(messages.length === 1 ? messages[0] : messages)
  check(JSON.stringify(structured.message) === expected, `the message is ${JSON.stringify(structured.message)}`)
  check(structured.level === level.toUpperCase(), `the level is ${structured.level}`)
  check(structured.timestamp === "1970-01-01T00:00:00.005Z", `the timestamp is ${structured.timestamp}`)
  check(structured.cause === undefined, "there is a cause")
  check(JSON.stringify(structured.annotations) === JSON.stringify(annotations), "the annotations differ")
  const elapsed = JSON.stringify(Object.fromEntries(list.slice(0, spans).map(([label, start]) => [label, 5 - start])))
  check(JSON.stringify(structured.spans) === elapsed, `the spans are ${JSON.stringify(structured.spans)}`)
  check(!json.includes("\n") && json === JSON.stringify(structured), `the JSON output is ${json}`)
}

type Method = "log" | "info" | "debug" | "trace" | "warn" | "error"

const methodOf: Record<LogLevel.Severity, Method> = {
  Trace: "trace",
  Debug: "debug",
  Info: "info",
  Warn: "warn",
  Error: "error",
  Fatal: "error"
}

/** Each logger that writes calls the promised method of the console once, with the output. */
export const consolesGetTheOutput = (level: LogLevel.Severity, wrapper: "log" | "error" | "leveled") => {
  const calls: Array<string> = []
  const write = (method: Method) => (...args: ReadonlyArray<unknown>) => calls.push(`${method} ${args}`)
  const console = Object.fromEntries(
    (["log", "info", "debug", "trace", "warn", "error"] as const).map((method) => [method, write(method)])
  ) as unknown as Console.Console
  const text = Logger.make<unknown, string>(({ message }) => `${message}!`)
  const wrap = { log: Logger.withConsoleLog, error: Logger.withConsoleError, leveled: Logger.withLeveledConsole }
  world.sync(
    Effect.logWithLevel(level)("a").pipe(
      Effect.provideService(References.MinimumLogLevel, "All"),
      Effect.provideService(Console.Console, console),
      Effect.provideService(Logger.CurrentLoggers, new Set([wrap[wrapper](text)]))
    )
  )
  const expected = `${wrapper === "leveled" ? methodOf[level] : wrapper} a!`
  check(calls.join() === expected, `calls ${calls} instead of ${expected}`)
}

/** `layer` replaces the loggers, or adds to them on request, and builds the ones that are effects. */
export const layersSetTheLoggers = (first: "plain" | "effect", isMerging: boolean, isRepeated: boolean) => {
  const names: Array<string> = []
  const named = (name: string) =>
    Logger.make(() => {
      names.push(name)
    })
  const added = named("added")
  const loggers = [first === "plain" ? added : Effect.succeed(added), named("second"), ...(isRepeated ? [added] : [])]
  world.sync(
    Effect.log("a").pipe(
      Effect.provide(Logger.layer(loggers, { mergeWithExisting: isMerging }) as Layer.Layer<never>),
      Effect.provideService(Logger.CurrentLoggers, new Set([named("old")]))
    )
  )
  const expected = [...(isMerging ? ["old"] : []), "added", "second"]
  check(names.join() === expected.join(), `runs ${names} instead of ${expected}`)
}

/** A log is an event of the current span, unless there is none, it's external, or it has ended. */
export const spansGetTheLogs = (
  current: "none" | "external" | "open" | "ended",
  message: Message,
  hasCause: boolean
) => {
  const events: Array<readonly [string, bigint, Record<string, unknown> | undefined]> = []
  const span = new Tracer.NativeSpan({
    name: "span",
    parent: undefined as any,
    annotations: Context.empty(),
    links: [],
    startTime: BigInt(0),
    kind: "internal",
    sampled: true
  })
  span.event = (name, time, attributes) => {
    events.push([name, time, attributes])
  }
  if (current === "ended") span.end(BigInt(1), undefined as any)
  const messages = [...messageOf[message], ...(hasCause ? [Cause.interrupt(1)] : [])]
  const log = Effect.logWarning(...messages).pipe(
    Effect.provideService(References.CurrentLogAnnotations, { k: 1 }),
    Effect.provideService(Logger.CurrentLoggers, new Set([Logger.tracerLogger]))
  )
  world.sync(
    current === "none" ? log : Effect.provideService(
      log,
      Tracer.ParentSpan,
      current === "external" ? Tracer.externalSpan({ traceId: "a", spanId: "b" }) : span
    )
  )
  check(events.length === (current === "open" ? 1 : 0), `${events.length} events`)
  for (const [, time, attributes] of events) {
    check(time === BigInt(5_000_000), `the time is ${time}`)
    check(attributes!.k === 1 && attributes!["effect.logLevel"] === "WARN", "an attribute is missing")
    check(("effect.cause" in attributes!) === hasCause, "the cause differs")
  }
}

export const isLoggerIsExact = (value: "logger" | "record" | "text" | "null") => {
  const values = { logger: Logger.formatJson, record: { log: () => {} }, text: "logger", null: null }
  check(Logger.isLogger(values[value]) === (value === "logger"), `isLogger is wrong for ${value}`)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
