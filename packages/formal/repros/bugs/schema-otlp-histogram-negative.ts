// `Metric.remove` promises that "a later update creates the series again from its initial state", and
// `OtlpMetrics` that a removed series doesn't "report a negative delta when recreated". When a histogram is
// removed and updated again between two exports with delta temporality, the exporter subtracts the old series
// from the new one: it sends a `count` and a `sum` of -2 beside bucket counts of 0. OTLP has an unsigned
// `count` that is the sum of the bucket counts. Counters and frequencies have a guard against this.
import { Effect, Layer, Metric } from "effect"
import * as HttpClient from "effect/http/HttpClient"
import * as HttpClientResponse from "effect/http/HttpClientResponse"
import * as OtlpExporter from "effect/observability/OtlpExporter"
import * as OtlpMetrics from "effect/observability/OtlpMetrics"
import * as OtlpSerialization from "effect/observability/OtlpSerialization"

const points: Array<{ readonly count: number; readonly sum: number; readonly bucketCounts: Array<number> }> = []
const client = HttpClient.make((request) =>
  Effect.sync(() => {
    const body = JSON.parse(new TextDecoder().decode((request.body as { readonly body: Uint8Array }).body))
    points.push(body.resourceMetrics[0].scopeMetrics[0].metrics[0].histogram.dataPoints[0])
    return HttpClientResponse.fromWeb(request, new Response(null, { status: 200 }))
  })
)
const layer = OtlpMetrics.layer({
  url: "http://localhost/v1/metrics",
  resource: { serviceName: "repro" },
  temporality: "delta",
  exportInterval: "1 hour"
}).pipe(Layer.provide([OtlpSerialization.layerJson, Layer.succeed(HttpClient.HttpClient, client)]))

const latency = Metric.histogram("latency", { boundaries: [1, 2] })
await Effect.gen(function*() {
  const flusher = yield* OtlpExporter.Flusher
  for (const value of [1, 1, 2]) yield* Metric.update(latency, value)
  yield* flusher.flush
  yield* Metric.remove(latency)
  yield* Metric.update(latency, 2)
  yield* flusher.flush
}).pipe(Effect.provide(layer), Effect.provideService(Metric.MetricRegistry, new Map()), Effect.runPromise)

for (const { bucketCounts, count, sum } of points) console.log({ count, sum, bucketCounts })
process.exitCode = points.some((point) => point.count < 0) ? 1 : 0
