// @heap 10000
// @mutant internal/arbitrary/runner.ts :: if (outcome._tag === initialFailure._tag) { => if (inspected > 0) {
// @mutant internal/arbitrary/runner.ts :: attempt: result.attempt, => attempt: 0,
// @mutant internal/arbitrary/runner.ts :: if (++discards > options.maxDiscards) { => if (++discards >= options.maxDiscards) {
import * as Arbitrary from "effect/Arbitrary"
import * as Effect from "effect/Effect"
import * as Result from "effect/Result"
import * as Schema from "effect/Schema"
import { check, World } from "../../src/World.ts"
import { build, type Parts, parts, type Shape } from "./schemas.ts"

Math.random = () => 0.5

const show = (value: unknown): string =>
  JSON.stringify(value, (_, part) =>
    typeof part === "number" && !Number.isFinite(part) || part === undefined
      ? `<${String(part)}>`
      : part) ?? "undefined"

/** Samples of a schema are values of it, as many as asked for, and the same for the same seed. */
export const samplesBelongToTheSchema = (shape: Shape, part: Parts, seed: 0 | 1) => {
  const schema = build(shape, ...parts[part])
  const is = Schema.is(schema)
  const arbitrary = Arbitrary.schema(schema)
  const sample = () => Effect.runSync(Arbitrary.sampleEffect(arbitrary, { count: 5, size: 3, seed }))
  const values = sample()
  check(values.length === 5, `${values.length} values`)
  for (const value of values) check(is(value), `${show(value)} isn't in the schema`)
  check(show(values) === show(sample()), "the same seed gives other values")
}

const Small = Schema.Int.check(Schema.isBetween({ minimum: 0, maximum: 20 }))

type Source = "schema" | "map" | "filter" | "filterMap" | "flatMap" | "array" | "tuple" | "record" | "custom"

/** Each source, with what its values must satisfy. */
const sources: Record<Source, readonly [Arbitrary.Arbitrary<any>, (value: any) => boolean]> = {
  schema: [Arbitrary.schema(Small), Schema.is(Small)],
  map: [Arbitrary.map(Arbitrary.schema(Small), (n) => n * 2), (n) => n % 2 === 0 && n >= 0 && n <= 40],
  filter: [Arbitrary.filter(Arbitrary.schema(Small), (n) => n % 3 !== 0), (n) => n % 3 !== 0 && n <= 20],
  filterMap: [
    Arbitrary.filterMap(Arbitrary.schema(Small), (n) => n > 2 ? Result.succeed(n + 100) : Result.fail("small")),
    (n) => n > 102 && n <= 120
  ],
  flatMap: [
    Arbitrary.flatMap(
      Arbitrary.schema(Small),
      (n) =>
        Arbitrary.map(Arbitrary.array(Arbitrary.Constant(n), { minLength: 1, maxLength: 3 }), (list) => [n, ...list])
    ),
    (list) => list.length >= 2 && list.length <= 4 && list.every((n: number) => n === list[0])
  ],
  array: [
    Arbitrary.array(Arbitrary.schema(Small), { minLength: 2, maxLength: 4 }),
    (list) => list.length >= 2 && list.length <= 4 && list.every(Schema.is(Small))
  ],
  tuple: [
    Arbitrary.all([Arbitrary.schema(Small), Arbitrary.Constant("x")]),
    ([n, x]) => Schema.is(Small)(n) && x === "x"
  ],
  record: [
    Arbitrary.all({ a: Arbitrary.schema(Small), b: Arbitrary.schema(Schema.Boolean) }),
    (value) => Object.keys(value).sort().join() === "a,b" && Schema.is(Small)(value.a) && typeof value.b === "boolean"
  ],
  custom: [Arbitrary.schema(Small, { shrink: (n) => [n - 1, -1] }), Schema.is(Small)]
}

const total = (value: unknown): number =>
  typeof value === "number"
    ? value
    : typeof value === "object"
    ? Object.values(value!).reduce((sum: number, part) => sum + total(part), 0)
    : 0

type Threshold = 0 | 5 | 12 | 1000
type Seed = 1 | 2 | 3

/**
 * A check passes only for a property that holds for its values. Otherwise its first and its smallest input fail
 * the property and belong to the source, and the replay token gives the same end.
 */
export const checksReportRealFailures = (
  source: Source,
  threshold: Threshold,
  seed: Seed,
  failure: "false" | "error"
) => {
  const [arbitrary, belongs] = sources[source]
  const seen: Array<unknown> = []
  const holds = (value: unknown) => total(value) <= threshold
  const property = (value: unknown): boolean | Effect.Effect<boolean, string> => {
    seen.push(value)
    return holds(value) || (failure === "false" ? false : Effect.fail("too large"))
  }
  const run = (options: Arbitrary.CheckOptions) => {
    seen.length = 0
    return Effect.runSync(Arbitrary.checkEffect(arbitrary, property, options))
  }
  const result = run({ runs: 6, seed })
  const inputs = [...seen]
  check(inputs.every(belongs), `${show(inputs)} has a foreign value`)
  if (result._tag === "Passed") {
    check(result.runs === 6 && inputs.length === 6 && inputs.every(holds), `passes with ${show(inputs)}`)
    check(Arbitrary.formatCheckFailure(result) === undefined, "a pass has a failure text")
    return
  }
  if (result._tag !== "Falsified") return check(false, `ends as ${result._tag}`)
  check(!holds(result.initialInput) && !holds(result.shrunkInput), "a reported input holds")
  check(belongs(result.shrunkInput), `${show(result.shrunkInput)} is a foreign value`)
  check(show(inputs[result.runs - 1]) === show(result.initialInput), "the first failure isn't the last run")
  check(inputs.slice(0, result.runs - 1).every(holds), "an earlier run failed")
  check(total(result.shrunkInput) <= total(result.initialInput), "the shrunk input is larger")
  check(result.shrinks > 0 || show(result.shrunkInput) === show(result.initialInput), "shrinks without a step")
  check(result.failure._tag === (failure === "false" ? "ReturnedFalse" : "PropertyError"), result.failure._tag)
  const again = run({ replay: result.replay, runs: 1, seed: 9 })
  if (again._tag !== "Falsified") return check(false, `the replay ends as ${again._tag}`)
  check(show(again.shrunkInput) === show(result.shrunkInput), `the replay ends at ${show(again.shrunkInput)}`)
  check(again.runs === 1 && again.replay === result.replay, "the replay reports other coordinates")
}

/** The smallest failure of a bound on a number is the number after it. */
export const integersShrinkToTheBound = (threshold: 0 | 3 | 7, seed: Seed, isCustom: boolean) => {
  const result = Effect.runSync(
    Arbitrary.checkEffect(sources[isCustom ? "custom" : "schema"][0], (n) => n <= threshold, { runs: 50, seed })
  )
  check(result._tag === "Falsified" && result.shrunkInput === threshold + 1, `ends at ${show(result)}`)
}

/** No more candidates than `maxShrinks` are tried, and rejected ones count. */
export const shrinksAreBounded = (source: Source, maxShrinks: 0 | 1 | 3, seed: Seed) => {
  let evaluations = 0
  const result = Effect.runSync(Arbitrary.checkEffect(sources[source][0], () => {
    evaluations++
    return false
  }, { runs: 1, seed, maxShrinks }))
  check(result._tag === "Falsified", result._tag)
  if (result._tag === "Falsified") {
    check(result.shrinks <= maxShrinks && evaluations - 1 <= maxShrinks, `${evaluations - 1} candidates`)
  }
}

/** Discards are bounded, and reported with a seed that gives the same end. */
export const exhaustionIsReported = (maxDiscards: 0 | 1 | 4, seed: Seed, isSampling: boolean) => {
  let attempts = 0
  const never = Arbitrary.filter(Arbitrary.schema(Small), () => {
    attempts++
    return false
  })
  if (isSampling) {
    const error = Effect.runSync(Effect.flip(Arbitrary.sampleEffect(never, { count: 2, seed, maxDiscards })))
    check(error.generated === 0 && error.seed === seed, "the error has other counts")
    check(error.discards === attempts && attempts === maxDiscards + 1, `${error.discards} of ${attempts} discards`)
  } else {
    const result = Effect.runSync(Arbitrary.checkEffect(never, () => true, { runs: 2, seed, maxDiscards }))
    if (result._tag !== "Exhausted") return check(false, result._tag)
    check(result.runs === 0 && result.seed === seed, "the result has other counts")
    check(result.discards === attempts && attempts === maxDiscards + 1, `${result.discards} of ${attempts} discards`)
  }
}

/** Checking several values at a time changes no part of the result. */
export const concurrencyKeepsTheResult = (source: Source, threshold: Threshold, seed: Seed, concurrency: 2 | 3) => {
  const run = (limit: number) => {
    const world = new World()
    const fiber = world.fork(Arbitrary.checkEffect(
      sources[source][0],
      (value) => total(value) <= threshold,
      { runs: 6, seed, concurrency: limit }
    ))
    while (fiber.pollUnsafe() === undefined && world.runBatch()) {}
    return show(fiber.pollUnsafe())
  }
  const [one, many] = [run(1), run(concurrency)]
  check(one === many, `${many} instead of ${one}`)
}

/** Options of a call come before the global ones, and a copy of those is kept. */
export const globalOptionsAreDefaults = (hasGlobal: boolean, own: "none" | "undefined" | "3") => {
  const sample = { count: 2, seed: 1 }
  Arbitrary.configureGlobal(hasGlobal ? { sample, check: { runs: 4 } } : {})
  sample.count = 9
  try {
    const count = own === "none" ? {} : { count: own === "undefined" ? undefined : 3 }
    const values = Effect.runSync(Arbitrary.sampleEffect(sources.schema[0], { seed: 1, ...count }))
    const byDefault = Effect.runSync(Effect.suspend(() => {
      Arbitrary.configureGlobal({})
      return Arbitrary.sampleEffect(sources.schema[0], { seed: 1 })
    })).length
    check(values.length === (own === "3" ? 3 : hasGlobal ? 2 : byDefault), `${values.length} values`)
  } finally {
    Arbitrary.configureGlobal({})
  }
}

/** Bounds that no array can have are an error at once. */
export const invalidBoundsThrow = (min: "-1" | "0" | "0.5" | "2", maxLength: -1 | 1 | 2) => {
  const minLength = Number(min)
  let error: unknown
  try {
    Arbitrary.array(Arbitrary.Constant(0), { minLength, maxLength })
  } catch (thrown) {
    error = thrown
  }
  const isValid = Number.isInteger(minLength) && minLength >= 0 && maxLength >= minLength
  check(isValid ? error === undefined : error instanceof RangeError, `throws ${error}`)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
