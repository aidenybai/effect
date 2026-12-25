// @heap 10000
// @mutant observability/OtlpMetrics.ts :: reportCount = state.state.count - previousState.count => reportCount = state.state.count
// @mutant observability/OtlpMetrics.ts :: previousCounterState = nextCounterState => previousCounterState = new Map()
// @mutant observability/OtlpMetrics.ts :: reportValue = Math.max(0, value - previousValue) => reportValue = value
import * as ConfigProvider from "effect/ConfigProvider"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import type * as Exit from "effect/Exit"
import * as HttpBody from "effect/http/HttpBody"
import * as HttpClient from "effect/http/HttpClient"
import type { HttpClientError } from "effect/http/HttpClientError"
import * as Logger from "effect/Logger"
import * as Metric from "effect/Metric"
import * as OtlpExporter from "effect/observability/OtlpExporter"
import * as OtlpMetrics from "effect/observability/OtlpMetrics"
import { OtlpSerialization } from "effect/observability/OtlpSerialization"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

const maxObservations = 3
const world = new World()

/** One number per metric: a count of observations of the value 1. */
interface Report {
  readonly counter: number
  readonly histogram: number
  readonly sum: number
  readonly buckets: number
  readonly frequency: number
}

const nothing: Report = { counter: 0, histogram: 0, sum: 0, buckets: 0, frequency: 0 }

let snapshot = nothing
let snapshotTotal = 0
let request: { readonly report: Report; readonly total: number; readonly respond: (effect: any) => void } | undefined

let total = 0
let observations = 0
let accepted = 0
let ended = 0
let removals = 0
let rejections = 0
let reported = nothing

const readReport = (data: any): Report => {
  const metrics: ReadonlyArray<any> = data.resourceMetrics[0].scopeMetrics[0].metrics
  const pointOf = (name: string, kind: string) => metrics.find((metric) => metric.name === name)?.[kind].dataPoints[0]
  const histogram = pointOf("histogram", "histogram")
  return {
    counter: pointOf("counter", "sum")?.asDouble ?? 0,
    histogram: histogram?.count ?? 0,
    sum: histogram?.sum ?? 0,
    buckets: histogram?.bucketCounts.reduce((all: number, count: number) => all + count, 0) ?? 0,
    frequency: pointOf("frequency", "sum")?.asInt ?? 0
  }
}

const client = HttpClient.makeWith<HttpClientError, never, HttpClientError, never>(
  () =>
    Effect.callback<any>((resume) => {
      request = { report: snapshot, total: snapshotTotal, respond: resume }
    }),
  Effect.succeed as any
)

const flusher = world.sync(Effect.provide(Effect.service(OtlpExporter.Flusher), OtlpExporter.layerFlusher))
const context = world.context.pipe(
  Context.add(Scope.Scope, Scope.makeUnsafe()),
  Context.add(OtlpExporter.Flusher, flusher),
  Context.add(HttpClient.HttpClient, client),
  Context.add(Logger.CurrentLoggers, new Set()),
  Context.add(ConfigProvider.ConfigProvider, ConfigProvider.fromUnknown({})),
  Context.add(Metric.MetricRegistry, new Map()),
  Context.add(OtlpSerialization, {
    logs: () => HttpBody.empty,
    traces: () => HttpBody.empty,
    metrics: (data) => {
      snapshot = readReport(data)
      snapshotTotal = total
      return HttpBody.empty
    }
  })
) as Context.Context<any>

const started = Effect.runForkWith(context)(
  OtlpMetrics.make({
    url: "http://localhost/v1/metrics",
    resource: { serviceName: "model" },
    exportInterval: 10,
    temporality: "delta"
  }) as Effect.Effect<void>,
  { scheduler: world.scheduler }
)

const counter = Metric.counter("counter", { incremental: true })
const histogram = Metric.histogram("histogram", { boundaries: [0, 1] })
const frequency = Metric.frequency("frequency")
const run = (effect: Effect.Effect<void>) => Effect.runSyncWith(context)(effect)

export const observe = () => {
  // A series starts again only once its end was accepted: see repros/bugs/schema-otlp-histogram-negative.ts.
  if (observations === maxObservations || accepted > total || (request !== undefined && request.total > total)) return
  observations++
  total++
  run(Metric.update(counter, 1))
  run(Metric.update(histogram, 1))
  run(Metric.update(frequency, "word"))
}

export const remove = () => {
  if (removals === 1) return
  removals++
  total = 0
  for (const metric of [counter, histogram, frequency]) run(Metric.remove(metric as Metric.Metric<never, unknown>))
}

const add = (report: Report): Report => ({
  counter: reported.counter + report.counter,
  histogram: reported.histogram + report.histogram,
  sum: reported.sum + report.sum,
  buckets: reported.buckets + report.buckets,
  frequency: reported.frequency + report.frequency
})

const settle = () => {
  while (world.tasks.length > 0) world.runBatch()
}

export const respond = (status: 200 | 400) => {
  if (request === undefined || (status === 400 && rejections === 1)) return
  const { report, respond, total: value } = request
  request = undefined
  if (status === 200) {
    reported = add(report)
    if (value < accepted) ended += accepted
    accepted = value
  } else {
    rejections++
  }
  respond(Effect.succeed({ status, headers: {}, arrayBuffer: Effect.void }))
  settle()
}

/** The next export, after the interval or the pause that a rejected request causes. */
export const runTimer = () => {
  if (request !== undefined) return
  world.runTimer()
  settle()
}

export const isRunning = () => {
  const exit = started.pollUnsafe() as Exit.Exit<void> | undefined
  return exit !== undefined && exit._tag === "Success"
}

/** The three metrics and the parts of a histogram agree, and no difference is negative. */
export const reportsAgree = () =>
  Object.values(reported).every((value) => value === reported.counter) &&
  Object.values(snapshot).every((value) => value === snapshot.counter && value >= 0)

/** @refines ./OtlpDeltas.tla */
export const refinesOtlpDeltas = () => ({
  total,
  accepted,
  flying: request === undefined ? -1 : request.total,
  ended,
  reported: reported.counter
})

/**
 * The time and the ids of fibers only grow. What the exporter does next depends on the counts and on its timers.
 *
 * @view
 */
export const view = () => ({
  total,
  observations,
  accepted,
  ended,
  removals,
  rejections,
  reported,
  snapshot,
  flying: request === undefined ? -1 : request.total,
  timers: world.timers.map((timer) => timer.at - world.now)
})
