// @heap 10000
// @mutant Config.ts :: Result.isFailure(resolution) ? Result.succeed(defaultValue) : resolution => resolution
import * as Config from "effect/Config"
import * as ConfigProvider from "effect/ConfigProvider"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Schema from "effect/Schema"
import { check } from "../../src/World.ts"
import { show } from "./schemas.ts"

/** What a source has for a key: a number, text that isn't one, nothing, or it can't be read. */
type Entry = "valid" | "invalid" | "missing" | "broken"
type Leaf = "x" | "y"
type Combinator = "plain" | "default" | "option" | "orElse" | "map" | "mapFails" | "flatMap"

/** The meaning of a config, from the docs: a value, semantic absence, or a failure that no default recovers. */
type Meaning = { readonly value: unknown } | "absent" | "failed"

const entryOf: Record<Entry, Meaning> = { valid: { value: 7 }, invalid: "failed", missing: "absent", broken: "failed" }

const providerOf = (entries: Record<Leaf, Entry>) =>
  ConfigProvider.make((path) => {
    const entry = entries[path[path.length - 1] as Leaf] ?? "missing"
    return entry === "broken"
      ? Effect.fail(new ConfigProvider.SourceError({ message: "unreadable" }))
      : Effect.succeed(entry === "missing" ? undefined : ConfigProvider.makeValue(entry === "valid" ? "7" : "seven"))
  })

const failure = new Config.ConfigError(new ConfigProvider.SourceError({ message: "refused" }))

const configOf = (combinator: Combinator, first: Config.Config<any>, second: Config.Config<any>) => {
  switch (combinator) {
    case "plain":
      return first
    case "default":
      return first.pipe(Config.withDefault(0))
    case "option":
      return first.pipe(Config.option, Config.map((option) => option._tag))
    case "orElse":
      return first.pipe(Config.orElse(() => second))
    case "map":
      return first.pipe(Config.map((value) => [value]))
    case "mapFails":
      return first.pipe(Config.mapEffect(() => Effect.fail(failure)))
    case "flatMap":
      return first.pipe(Config.flatMap((value) => second.pipe(Config.map((other) => [value, other]))))
  }
}

const hasValue = (meaning: Meaning): meaning is { readonly value: unknown } => typeof meaning === "object"

const meaningOf = (combinator: Combinator, first: Meaning, second: Meaning): Meaning => {
  switch (combinator) {
    case "plain":
      return first
    case "default":
      return first === "absent" ? { value: 0 } : first
    case "option":
      return first === "failed" ? first : { value: hasValue(first) ? "Some" : "None" }
    case "orElse":
      return hasValue(first) ? first : second
    case "map":
      return hasValue(first) ? { value: [first.value] } : first
    case "mapFails":
      return hasValue(first) ? "failed" : first
    case "flatMap":
      if (!hasValue(first)) return first
      return hasValue(second) ? { value: [first.value, second.value] } : second
  }
}

const matches = (config: Config.Config<any>, provider: ConfigProvider.ConfigProvider, meaning: Meaning) => {
  const exit = Effect.runSyncExit(config.parse(provider))
  // Only a default tells absence from a failure.
  const recovered = Effect.runSyncExit(config.pipe(Config.withDefault("recovered")).parse(provider))
  if (hasValue(meaning)) {
    check(Exit.isSuccess(exit) && show(exit.value) === show(meaning.value), `${show(meaning)} was promised`)
    check(Exit.isSuccess(recovered) && show(recovered.value) === show(meaning.value), "a default replaces a value")
  } else {
    check(Exit.isFailure(exit), "an absent or broken config has a value")
    check(Exit.isSuccess(recovered) === (meaning === "absent"), "a default recovers a failure, or no absence")
  }
}

const [x, y] = [Config.Finite("x"), Config.Finite("y")]

/** Absence and failure go through each combinator, and through two of them, as the docs say. */
export const combinatorsKeepTheMeaning = (a: Entry, b: Entry, inner: Combinator, outer: Combinator) => {
  const first = configOf(inner, x, y)
  const meaning = meaningOf(inner, entryOf[a], entryOf[b])
  matches(configOf(outer, first, y), providerOf({ x: a, y: b }), meaningOf(outer, meaning, entryOf[b]))
}

/** A group is absent when a child is absent and none fails, however the group is written. */
export const groupsAreAbsentTogether = (a: Entry, b: Entry, inner: Combinator) => {
  const first = configOf(inner, x, y)
  const children = [meaningOf(inner, entryOf[a], entryOf[b]), entryOf[b]]
  const whole: Meaning = children.includes("failed") ? "failed" : children.includes("absent") ? "absent" : { value: 0 }
  const values = children.map((child) => hasValue(child) ? child.value : undefined)
  const provider = providerOf({ x: a, y: b })
  matches(Config.all([first, y]), provider, hasValue(whole) ? { value: values } : whole)
  matches(Config.all(new Set([first, y])), provider, hasValue(whole) ? { value: values } : whole)
  const record = hasValue(whole) ? { value: { first: values[0], second: { y: values[1] } } } : whole
  matches(Config.all({ first, second: Config.all({ y }) }), provider, record)
  matches(Config.unwrap<any>({ first, second: { y } }), provider, record)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
