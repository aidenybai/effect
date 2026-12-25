// @heap 10000
// @mutant observability/OtlpLogger.ts :: if (disabled || !endpoint || !exporters.includes("otlp")) { => if (!endpoint || !exporters.includes("otlp")) {
// @mutant observability/internal/otlpEnv.ts :: const slash = url.pathname.endsWith("/") ? "" : "/" => const slash = "/"
// @mutant observability/internal/otlpEnv.ts :: headersRecord("OTEL_EXPORTER_OTLP_HEADERS") => headersRecord("OTEL_HEADERS")
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that read URLs.
import "./url.ts"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Layer from "effect/Layer"
import * as Metric from "effect/Metric"
import * as Otlp from "effect/observability/Otlp"
import * as OtlpLogger from "effect/observability/OtlpLogger"
import * as OtlpMetrics from "effect/observability/OtlpMetrics"
import * as OtlpTracer from "effect/observability/OtlpTracer"
import * as Option from "effect/Option"
import * as Tracer from "effect/Tracer"
import { check } from "../../src/World.ts"
import { build, type Kind, type Signals } from "./otlpSignals.ts"

// Ids of spans are random, and the laws don't read them.
Math.random = () => 0.5

const kinds: ReadonlyArray<Kind> = ["logs", "metrics", "traces"]

/** Gives each signal something to send. */
const emit = (signals: Signals) => {
  signals.run(Effect.gen(function*() {
    yield* Effect.log("a")
    yield* Metric.update(Metric.counter("c"), 1)
    const tracer = yield* Effect.service(Tracer.Tracer)
    tracer.span({
      name: "s",
      parent: Option.none(),
      annotations: Context.empty(),
      links: [],
      startTime: BigInt(0),
      kind: "internal",
      root: true,
      sampled: true
    }).end(BigInt(1), Exit.void)
  }))
  return signals.flush()
}

const layers: Record<Kind, (options?: any) => Layer.Layer<any, any, any>> = {
  logs: OtlpLogger.layerFromConfig,
  metrics: OtlpMetrics.layerFromConfig,
  traces: OtlpTracer.layerFromConfig
}

type Endpoint = "none" | "base" | "baseSlash" | "own" | "both"

/** A signal is sent when it has an endpoint and `otlp` is one of its exporters, to the endpoint of its own first. */
export const variablesTurnSignalsOn = (
  kind: Kind,
  endpoint: Endpoint,
  exporter: "none" | "otlp" | "list" | "other",
  disabled: "none" | "true" | "false"
) => {
  const NAME = kind.toUpperCase()
  const hasBase = endpoint !== "none" && endpoint !== "own"
  const hasOwn = endpoint === "own" || endpoint === "both"
  const signals = build(layers[kind](), {
    OTEL_SERVICE_NAME: "model",
    ...(hasBase ? { OTEL_EXPORTER_OTLP_ENDPOINT: `http://base/x${endpoint === "baseSlash" ? "/" : ""}` } : {}),
    ...(hasOwn ? { [`OTEL_EXPORTER_OTLP_${NAME}_ENDPOINT`]: "http://own/y" } : {}),
    ...(exporter === "none"
      ? {}
      : { [`OTEL_${NAME}_EXPORTER`]: { otlp: "otlp", list: "console, OTLP", other: "console" }[exporter] }),
    ...(disabled === "none" ? {} : { OTEL_SDK_DISABLED: disabled })
  })
  check(signals.isBuilt, "the layer fails")
  const isOn = endpoint !== "none" && (exporter === "otlp" || exporter === "list") && disabled !== "true"
  const urls = emit(signals).sent.map(({ url }) => url)
  const expected = isOn ? [hasOwn ? "http://own/y" : `http://base/x/v1/${kind}`] : []
  check(urls.join() === expected.join(), `sends to ${urls} instead of ${expected}`)
}

/** Headers in code come before the ones of the signal, and those before the common ones. */
export const headersHaveAnOrder = (kind: Kind, hasOption: boolean, hasOwn: boolean, hasBase: boolean) => {
  const NAME = kind.toUpperCase()
  const signals = build(layers[kind](hasOption ? { headers: { h: "option" } } : undefined), {
    OTEL_SERVICE_NAME: "model",
    OTEL_EXPORTER_OTLP_ENDPOINT: "http://base",
    [`OTEL_${NAME}_EXPORTER`]: "otlp",
    ...(hasOwn ? { [`OTEL_EXPORTER_OTLP_${NAME}_HEADERS`]: "h=own%20one" } : {}),
    ...(hasBase ? { OTEL_EXPORTER_OTLP_HEADERS: "h=base,g=1" } : {})
  })
  const { sent } = emit(signals)
  check(sent.length === 1, `${sent.length} requests`)
  const expected = hasOption ? "option" : hasOwn ? "own one" : hasBase ? "base" : undefined
  check(sent[0].headers.h === expected, `the header is ${sent[0].headers.h}`)
}

/** `Otlp.layer` sends each signal to its path below the base URL, with the same headers. */
export const allSignalsShareTheOptions = (
  base: "http://base" | "http://base/" | "http://base/x" | "http://base/x/"
) => {
  const { sent } = emit(build(Otlp.layer({ baseUrl: base, resource: { serviceName: "model" }, headers: { h: "1" } })))
  const urls = sent.map(({ url }) => url).sort()
  const root = base.endsWith("/") ? base.slice(0, -1) : base
  check(urls.join() === kinds.map((kind) => `${root}/v1/${kind}`).join(), `sends to ${urls}`)
  check(sent.every(({ headers }) => headers.h === "1"), "a header is missing")
}

/** The names of the samplers mean what OpenTelemetry says, and another name fails the layer. */
export const samplersHaveNames = (
  name: "none" | "always_on" | "always_off" | "traceidratio" | "other",
  isParentBased: boolean,
  argument: "none" | "0" | "1",
  parentIs: "missing" | "sampled" | "dropped"
) => {
  const signals = build(OtlpTracer.layerFromConfig(), {
    OTEL_SERVICE_NAME: "model",
    OTEL_EXPORTER_OTLP_ENDPOINT: "http://base",
    OTEL_TRACES_EXPORTER: "otlp",
    ...(name === "none" ? {} : { OTEL_TRACES_SAMPLER: `${isParentBased ? "parentbased_" : ""}${name}` }),
    ...(argument === "none" ? {} : { OTEL_TRACES_SAMPLER_ARG: argument })
  })
  check(signals.isBuilt === (name !== "other"), "accepts another sampler")
  if (name === "other") return
  const tracer = signals.run(Effect.service(Tracer.Tracer))
  const parent = Tracer.externalSpan({ traceId: "ab", spanId: "cd", sampled: parentIs === "sampled" })
  const { sampled } = tracer.span({
    name: "s",
    parent: parentIs === "missing" ? Option.none() : Option.some(parent),
    annotations: Context.empty(),
    links: [],
    startTime: BigInt(0),
    kind: "internal",
    root: false,
    sampled: true
  })
  const byName = name === "none" || name === "always_on" || (name === "traceidratio" && argument !== "0")
  const isByParent = isParentBased && name !== "none" && parentIs !== "missing"
  check(sampled === (isByParent ? parentIs === "sampled" : byName), "the decision differs")
}

/**
 * The laws only change counters of ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
