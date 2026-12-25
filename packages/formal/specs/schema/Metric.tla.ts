// @heap 10000
// @mutant Metric.ts :: if (value <= boundaries[from]) { => if (value < boundaries[from]) {
// @mutant Metric.ts :: if (age >= 0 && age <= this.#maxAge) { => if (age >= 0) {
// @mutant Metric.ts :: const target = head % this.#maxSize => const target = 0
// @mutant Metric.ts :: slot.#extraAttributes = extraAttributes => slot.#extraAttributes ??= extraAttributes
import * as Effect from "effect/Effect"
import * as Metric from "effect/Metric"
import { World } from "../../src/World.ts"

type Series = "none" | "x"

interface Observation {
  readonly series: Series
  readonly value: number
  readonly at: number
}

const maxAge = 1
const maxSize = 2

const counter = Metric.counter("counter")
const incremental = Metric.counter("incremental", { incremental: true })
const gauge = Metric.gauge("gauge")
const level = Metric.gauge("level")
const words = Metric.frequency("words", { preregisteredWords: ["1"] })
const histogram = Metric.histogram("histogram", { boundaries: [2, -1, 1] })
const summary = Metric.summary("summary", { maxAge, maxSize, quantiles: [1, 0, 0.5] })
const removals = [
  Metric.remove(counter),
  Metric.remove(incremental),
  Metric.remove(gauge),
  Metric.remove(level),
  Metric.remove(words),
  Metric.remove(histogram),
  Metric.remove(summary)
]

const world = new World()

/** What the metrics saw, which a promise about a read speaks of. */
let history: Array<Observation> = []
let forks = 0
let pending: Array<Pick<Observation, "series" | "value">> = []

const within = (series: Series) => <A>(effect: Effect.Effect<A>) =>
  series === "none" ? effect : Effect.provideService(effect, Metric.CurrentMetricAttributes, { series })

const read = (series: Series) =>
  world.sync(
    within(series)(Effect.all({
      counter: Metric.value(counter),
      incremental: Metric.value(incremental),
      gauge: Metric.value(gauge),
      level: Metric.value(level),
      words: Metric.value(words),
      histogram: Metric.value(histogram),
      summary: Metric.value(summary)
    }))
  )

// A read registers its metric, so an invariant can't read. Each action does, and keeps what it read.
let reads = { none: read("none"), x: read("x") }

const readAgain = () => {
  reads = { none: read("none"), x: read("x") }
}

/** The fiber observes a value once the scheduler gives it a turn. */
export const observe = (value: -1 | 2, series: Series) => {
  if (forks === 3 || pending.length === 2) return
  forks++
  pending = [...pending, { series, value }]
  world.fork(
    Effect.yieldNow.pipe(
      Effect.andThen(Effect.sync(() => {
        history = [...history, { series, value, at: world.now }]
      })),
      Effect.andThen(Metric.update(counter, value)),
      Effect.andThen(Metric.update(incremental, value)),
      Effect.andThen(Metric.update(gauge, value)),
      Effect.andThen(Metric.modify(level, value)),
      Effect.andThen(Metric.update(words, String(value))),
      Effect.andThen(Metric.update(histogram, value)),
      Effect.andThen(Metric.update(summary, value)),
      within(series)
    )
  )
}

export const runTask = (index: 0 | 1 | 2) => {
  if (index < pending.length) pending = pending.filter((_, other) => other !== index)
  world.runTask(index)
  readAgain()
}

export const wait = () => {
  if (world.now < 2) world.now++
  readAgain()
}

/** Removes the series of the attributes, and no other one. */
export const remove = (series: "x") => {
  for (const removal of removals) world.sync(within(series)(removal))
  history = history.filter((observation) => observation.series !== series)
  readAgain()
}

const everySeries = (holds: (series: Series, values: ReadonlyArray<number>) => boolean): boolean =>
  (["none", "x"] as const).every((series) =>
    holds(series, history.filter((observation) => observation.series === series).map(({ value }) => value))
  )

const sum = (values: ReadonlyArray<number>) => values.reduce((total, value) => total + value, 0)

export const countersAddUp = () =>
  everySeries((series, values) =>
    reads[series].counter.count === sum(values) &&
    reads[series].incremental.count === sum(values.filter((value) => value > 0))
  )

export const gaugesKeepTheLastValue = () =>
  everySeries((series, values) =>
    reads[series].gauge.value === (values.at(-1) ?? 0) && reads[series].level.value === sum(values)
  )

export const frequencyCountsEachWord = () =>
  everySeries((series, values) => {
    const { occurrences } = reads[series].words
    return occurrences.has("1") &&
      [-1, 1, 2].every((word) =>
        (occurrences.get(String(word)) ?? 0) === values.filter((value) => value === word).length
      )
  })

/** HistogramProofs.tla proves the buckets for any boundaries and any number of values. */
export const bucketsCountUpToTheirBoundary = () =>
  everySeries((series, values) => {
    const state = reads[series].histogram
    return state.count === values.length && state.sum === sum(values) &&
      state.buckets.map(([boundary]) => boundary).join() === "-1,1,2" &&
      state.buckets.every(([boundary, count]) => count === values.filter((value) => value <= boundary).length) &&
      (values.length === 0 || state.min === Math.min(...values) && state.max === Math.max(...values))
  })

/** A quantile q is the least recent sample that at least a share q of them doesn't exceed. */
export const quantilesUseTheRecentSamples = () =>
  everySeries((series, values) => {
    const state = reads[series].summary
    const samples = history
      .filter((observation) => observation.series === series)
      .slice(-maxSize)
      .filter(({ at }) => world.now - at <= maxAge)
      .map(({ value }) => value)
    return state.count === values.length && state.sum === sum(values) &&
      state.quantiles.map(([quantile]) => quantile).join() === "0,0.5,1" &&
      state.quantiles.every(([quantile, value]) => {
        const enough = samples.filter((sample) =>
          samples.filter((other) => other <= sample).length >= Math.max(1, quantile * samples.length)
        )
        return samples.length === 0 ? value === undefined : value === Math.min(...enough)
      })
  })

/**
 * The rest of the state follows from this, up to ids of fibers and the caches
 * of the metrics, which each action leaves at the last read.
 *
 * @view
 */
export const view = () => ({ history, pending, forks, now: world.now })
