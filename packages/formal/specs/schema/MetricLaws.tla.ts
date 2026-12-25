// @mutant Metric.ts :: return new MetricTransform(self, identity, addAttributesToContext(attributes)) => return new MetricTransform(self, identity, identity)
// @mutant Metric.ts :: mergeAttributes(options?.attributes, { time_unit: "milliseconds" }) => mergeAttributes({ time_unit: "milliseconds" }, undefined)
// @mutant Metric.ts :: fibersActive.modifyUnsafe(-1, context) => fibersActive.modifyUnsafe(0, context)
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Metric from "effect/Metric"
import { check, World } from "../../src/World.ts"

type Update = "-1" | "0" | "1" | "2.5"

/** Runs with a registry of its own. */
const run = <A>(effect: Effect.Effect<A, unknown>): A =>
  new World().sync(Effect.provideService(effect, Metric.MetricRegistry, new Map()))

const isAscending = (list: ReadonlyArray<number>) => list.every((item, index) => index === 0 || list[index - 1] < item)

/**
 * Boundaries are positive, end in infinity, and have each value of the sequence once.
 *
 * With a count of 1 there is one too many: see `repros/bugs/schema-metric-boundaries.ts`.
 */
export const boundariesAreNormal = (from: Update, step: 0 | 1 | 2, count: 2 | 3 | 4) => {
  const start = Number(from)
  const linear = Metric.linearBoundaries({ start, width: step, count })
  const exponential = Metric.exponentialBoundaries({ start, factor: step, count })
  const indexes = [0, 1, 2].slice(0, count - 1)
  const expect = (actual: ReadonlyArray<number>, values: ReadonlyArray<number>) => {
    const expected = [...new Set(values.filter((value) => value > 0)), Infinity]
    check(actual.join() === expected.join(), `${actual} instead of ${expected}`)
  }
  expect(linear, indexes.map((index) => start + index * step))
  expect(exponential, indexes.map((index) => start * step ** index))
  check(isAscending(linear), `${linear} isn't ascending`)
}

type Attributes = "none" | "a" | "b" | "ab" | "a2"
const attributes: Record<Attributes, Record<string, string>> = {
  none: {},
  a: { a: "1" },
  b: { b: "1" },
  ab: { a: "1", b: "1" },
  a2: { a: "2" }
}
const merge = (own: Attributes, added: Attributes) =>
  JSON.stringify(Object.entries({ ...attributes[own], ...attributes[added] }).sort())

/** Metrics with the same name and the same attributes, wherever these come from, are one series. */
export const attributesNameTheSeries = (own: Attributes, added: Attributes, other: Attributes, isAmbient: boolean) => {
  // Which of two values for one attribute wins is left out.
  if (own !== added && Object.keys(attributes[own]).some((key) => key in attributes[added])) return
  const first = Metric.counter("c", { attributes: attributes[own] })
  const second = Metric.counter("c", { attributes: attributes[other] })
  const [one, two, snapshots] = run(Effect.gen(function*() {
    const scoped = isAmbient ? first : Metric.withAttributes(first, attributes[added])
    const provide = <A>(effect: Effect.Effect<A>) =>
      isAmbient ? Effect.provideService(effect, Metric.CurrentMetricAttributes, attributes[added]) : effect
    yield* provide(Metric.update(scoped, 1))
    yield* Metric.update(second, 2)
    const { count } = yield* provide(Metric.value(scoped))
    return [count, (yield* Metric.value(second)).count, yield* Metric.snapshot] as const
  }))
  const isSame = merge(own, added) === merge(other, "none")
  check(one === (isSame ? 3 : 1) && two === (isSame ? 3 : 2), `counts ${one} and ${two}`)
  check(snapshots.length === (isSame ? 1 : 2), `${snapshots.length} series`)
  check(snapshots.every(({ id, type }) => id === "c" && type === "Counter"), "another metric")
}

/** `mapInput` and `withConstantInput` change what is observed, not the series. */
export const inputsAreMapped = (factor: Update, fixedInput: Update, kind: "counter" | "gauge") => {
  const [input, constant] = [Number(factor), Number(fixedInput)]
  const metric: Metric.Metric<number, any> = kind === "counter" ? Metric.counter("m") : Metric.gauge("m")
  const read = (state: any) => kind === "counter" ? state.count : state.value
  const [mapped, fixed] = run(Effect.gen(function*() {
    yield* Metric.update(Metric.mapInput(metric, (text: string) => text.length * input), "ab")
    const before = read(yield* Metric.value(metric))
    yield* Metric.update(Metric.withConstantInput(metric, constant), "ignored")
    return [before, read(yield* Metric.value(metric))]
  }))
  check(mapped === 2 * input, `observes ${mapped}`)
  check(fixed === (kind === "counter" ? 2 * input + constant : constant), `then has ${fixed}`)
}

/** A timer counts milliseconds, and says so in an attribute. */
export const timersCountMilliseconds = (unit: "seconds" | "millis", amount: 1 | 3, hasAttributes: boolean) => {
  const timer = Metric.timer("t", { boundaries: [100, 2000], ...(hasAttributes ? { attributes: { a: "1" } } : {}) })
  const [state, [snapshot]] = run(Effect.gen(function*() {
    yield* Metric.update(timer, unit === "seconds" ? Duration.seconds(amount) : Duration.millis(amount))
    return [yield* Metric.value(timer), yield* Metric.snapshot] as const
  }))
  const millis = unit === "seconds" ? amount * 1000 : amount
  check(state.count === 1 && state.sum === millis && state.min === millis && state.max === millis, `has ${state.sum}`)
  const buckets = state.buckets.map(([, count]) => count).join()
  const expected = [100, 2000].map((bound) => millis <= bound ? 1 : 0).join()
  check(buckets.startsWith(expected), `the buckets are ${buckets}`)
  check((snapshot.attributes as any)?.time_unit === "milliseconds", "the unit is missing")
  check((snapshot.attributes as any)?.a === (hasAttributes ? "1" : undefined), "another attribute")
}

/** While they are on, each child fiber is counted when it starts and when it ends, by its outcome. */
export const childFibersAreCounted = (
  first: "succeeds" | "fails",
  second: "succeeds" | "fails" | "runs",
  isOn: boolean
) => {
  const child = { succeeds: Effect.void, fails: Effect.fail("no"), runs: Effect.never }
  const world = new World()
  const registry: any = new Map()
  const fiber = world.fork(Effect.provideService(
    (isOn ? Metric.enableRuntimeMetrics : Metric.disableRuntimeMetrics)(Effect.gen(function*() {
      const fibers = [yield* Effect.forkChild(child[first]), yield* Effect.forkChild(child[second])]
      yield* Fiber.await(fibers[0])
      if (second !== "runs") yield* Fiber.await(fibers[1])
      return yield* Metric.snapshot
    })) as Effect.Effect<ReadonlyArray<any>>,
    Metric.MetricRegistry,
    registry
  ))
  while (fiber.pollUnsafe() === undefined && world.runBatch()) {}
  const exit: any = fiber.pollUnsafe()
  check(exit?._tag === "Success", "the parent doesn't end")
  const count = (id: string) => {
    const state = exit.value.find((metric: any) => metric.id === id)?.state
    return Number(state?.count ?? state?.value ?? 0)
  }
  const of = (outcome: string) => isOn ? [first, second].filter((other) => other === outcome).length : 0
  check(count("child_fibers_started") === (isOn ? 2 : 0), `${count("child_fibers_started")} started`)
  check(count("child_fibers_active") === of("runs"), `${count("child_fibers_active")} active`)
  check(count("child_fiber_successes") === of("succeeds"), `${count("child_fiber_successes")} successes`)
  check(count("child_fiber_failures") === of("fails"), `${count("child_fiber_failures")} failures`)
}

export const isMetricIsExact = (value: "metric" | "mapped" | "record" | "null") => {
  const counter = Metric.counter("c")
  const values = { metric: counter, mapped: Metric.withConstantInput(counter, 1), record: { id: "c" }, null: null }
  check(Metric.isMetric(values[value]) === (value === "metric" || value === "mapped"), `isMetric is wrong for ${value}`)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
