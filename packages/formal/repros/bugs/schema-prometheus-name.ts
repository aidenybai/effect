// `PrometheusMetrics.format` promises the Prometheus exposition format, where a metric name has at
// least one character. An id without ASCII letters, digits or colons is replaced by `_` and then
// stripped to an empty name, so the sample line is ` 1` and a scraper rejects the page.
import { Effect, Metric } from "effect"
import * as PrometheusMetrics from "effect/observability/PrometheusMetrics"

const page = await Metric.update(Metric.counter("日本"), 1).pipe(
  Effect.andThen(PrometheusMetrics.format()),
  Effect.provideService(Metric.MetricRegistry, new Map()),
  Effect.runPromise
)
console.log(JSON.stringify(page))
const samples = page.split("\n").filter((line) => line !== "" && !line.startsWith("#"))
process.exitCode = samples.every((line) => /^[a-zA-Z_:][a-zA-Z0-9_:]*(\{.*\})? /.test(line)) ? 0 : 1
