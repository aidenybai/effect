// @heap 10000
// @mutant observability/PrometheusMetrics.ts :: sanitized = sanitized.replace(/_$/, "") => sanitized = sanitized.slice(0, -1)
// @mutant observability/PrometheusMetrics.ts :: .replace(/"/g, "\\\"") => .replace(/"/g, "'")
// @mutant observability/PrometheusMetrics.ts :: [["le", boundary.toString()]] => [["le", String(i)]]
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Metric from "effect/Metric"
import * as PrometheusMetrics from "effect/observability/PrometheusMetrics"
import { check, World } from "../../src/World.ts"

interface Sample {
  readonly name: string
  readonly labels: Record<string, string>
  readonly value: string
}

/** Reads the exposition format: samples, and the type of each family. */
const parse = (text: string) => {
  check(text.endsWith("\n"), "the last line has no line break")
  const types: Record<string, string> = {}
  const helps: Record<string, string> = {}
  const samples: Array<Sample> = []
  for (const line of text.slice(0, -1).split("\n")) {
    const comment = /^# (TYPE|HELP) ([a-zA-Z_:][a-zA-Z0-9_:]*) (.*)$/.exec(line)
    if (comment !== null) {
      const target = comment[1] === "TYPE" ? types : helps
      check(!(comment[2] in target), `two ${comment[1]} lines for ${comment[2]}`)
      target[comment[2]] = comment[3]
      continue
    }
    const sample = /^([a-zA-Z_:][a-zA-Z0-9_:]*)(?:\{(.*)\})? (\S+)$/.exec(line)
    if (sample === null) throw new Error(`not a sample: ${JSON.stringify(line)}`)
    const labels: Record<string, string> = {}
    let rest = sample[2] ?? ""
    while (rest !== "") {
      const label = /^([a-zA-Z_][a-zA-Z0-9_]*)="((?:[^"\\]|\\["\\n])*)"(?:,|$)/.exec(rest)
      if (label === null) throw new Error(`not a label: ${JSON.stringify(rest)}`)
      check(!(label[1] in labels), `two labels ${label[1]}`)
      labels[label[1]] = label[2].replace(/\\(.)/g, (_, char) => char === "n" ? "\n" : char)
      rest = rest.slice(label[0].length)
    }
    samples.push({ name: sample[1], labels, value: sample[3] })
  }
  return { types, helps, samples }
}

const scrape = <A>(updates: Effect.Effect<A>, options?: PrometheusMetrics.FormatOptions) => {
  const context = Context.add(new World().context, Metric.MetricRegistry, new Map())
  Effect.runSync(Effect.provideContext(updates, context))
  return parse(PrometheusMetrics.formatUnsafe(context, options))
}

type Letter = "a" | "1" | ":" | "_" | "-" | "é"

/**
 * An id without an ASCII letter, digit or colon gives an empty name:
 * repros/bugs/schema-prometheus-name.ts.
 */
export const namesAreValid = (id: Array<Letter>, prefix: "" | "9 app") => {
  if (!/[a1:]/.test(id.join(""))) return
  const { samples, types } = scrape(Metric.update(Metric.counter(id.join("")), 1), { prefix })
  check(samples.length === 1 && samples[0].value === "1", "the counter has another sample")
  check(types[samples[0].name] === "counter", "the counter has another type")
  check(samples[0].name.startsWith(prefix === "" ? "" : "_9_app_"), "the prefix is missing")
}

export const labelValuesRoundTrip = (
  value: Array<"a" | "\\" | "\"" | "\n" | "n" | "}" | ",">,
  description: "" | "\\\n"
) => {
  const text = value.join("")
  const { helps, samples } = scrape(
    Metric.update(Metric.gauge("gauge", { description, attributes: { "a-b": text } }), -1.5)
  )
  check(samples.length === 1 && samples[0].value === "-1.5", "the gauge has another sample")
  check(samples[0].labels["a_b"] === text, "the label has another value")
  check(helps.gauge === (description === "" ? undefined : "\\\\\\n"), "the help isn't escaped")
}

/** The buckets, quantiles and words are labels, and each family ends in its sum and its count. */
export const samplesMatchTheState = (values: Array<-1 | 1 | 3>, word: "a" | "\"") => {
  const { samples, types } = scrape(Effect.gen(function*() {
    const histogram = Metric.histogram("h", { boundaries: [1, 2, Infinity] })
    const summary = Metric.summary("s", { maxAge: "1 day", maxSize: 9, quantiles: [0, 1] })
    yield* Metric.value(histogram)
    yield* Metric.value(summary)
    for (const value of values) {
      yield* Metric.update(histogram, value)
      yield* Metric.update(summary, value)
      yield* Metric.update(Metric.frequency("f"), word)
    }
  }))
  const find = (name: string, key?: string, label?: string) => {
    const found = samples.filter((sample) =>
      sample.name === name && (key === undefined || sample.labels[key] === label)
    )
    check(found.length <= 1, `two samples of ${name}`)
    return found[0]?.value
  }
  const count = (limit: number) => String(values.filter((value) => value <= limit).length)
  const sum = String(values.reduce<number>((total, value) => total + value, 0))
  check(types.h === "histogram" && types.s === "summary", "a family has another type")
  check(find("h_bucket", "le", "1") === count(1) && find("h_bucket", "le", "2") === count(2), "a bucket differs")
  check(find("h_bucket", "le", "+Inf") === count(9), "the last bucket differs")
  check(find("h_sum") === sum && find("h_count") === count(9), "the histogram differs")
  check(find("s_sum") === sum && find("s_count") === count(9), "the summary differs")
  const isEmpty = values.length === 0
  check(find("s", "quantile", "0") === (isEmpty ? undefined : String(Math.min(...values))), "the minimum differs")
  check(find("s", "quantile", "1") === (isEmpty ? undefined : String(Math.max(...values))), "the maximum differs")
  check(find("f", "key", word) === (isEmpty ? undefined : count(9)), "the frequency differs")
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
