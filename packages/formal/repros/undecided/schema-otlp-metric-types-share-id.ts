// The registry of `Metric` keeps a counter and a gauge with the same id apart, and `PrometheusMetrics` prints
// both values, under the type of the first. `OtlpMetrics` groups the series by id alone, so its snapshot throws a TypeError, and the exporter stops
// for 60 seconds each time: no metric of the program is exported. No doc says that an id has one type.
import { Effect, Layer, Logger, Metric } from "effect"
import * as HttpClient from "effect/http/HttpClient"
import * as HttpClientResponse from "effect/http/HttpClientResponse"
import * as OtlpExporter from "effect/observability/OtlpExporter"
import * as OtlpMetrics from "effect/observability/OtlpMetrics"
import * as OtlpSerialization from "effect/observability/OtlpSerialization"

let requests = 0
const client = HttpClient.make((request) =>
  Effect.sync(() => {
    requests++
    return HttpClientResponse.fromWeb(request, new Response(null, { status: 200 }))
  })
)
const layer = OtlpMetrics.layer({
  url: "http://localhost/v1/metrics",
  resource: { serviceName: "repro" },
  exportInterval: "1 hour"
}).pipe(Layer.provide([OtlpSerialization.layerJson, Layer.succeed(HttpClient.HttpClient, client)]))

await Effect.gen(function*() {
  const flusher = yield* OtlpExporter.Flusher
  yield* Metric.update(Metric.counter("jobs"), 1)
  yield* Metric.update(Metric.gauge("jobs"), 5)
  yield* Metric.update(Metric.counter("unrelated"), 1)
  yield* flusher.flush
}).pipe(
  Effect.provide(layer),
  Effect.provide(Logger.layer([])),
  Effect.provideService(Metric.MetricRegistry, new Map()),
  Effect.runPromise
)
console.log({ requests })
process.exitCode = requests === 0 ? 1 : 0
