// @mutant ai/EmbeddingModel.ts :: entries[i].completeUnsafe(Exit.succeed(embeddings[i])) => entries[i].completeUnsafe(Exit.succeed(embeddings[0]))
// @mutant ai/EmbeddingModel.ts :: if (results.length !== inputLength) { => if (results.length < inputLength) {
// @mutant ai/Telemetry.ts :: if (Predicate.isNotNullish(value)) { => if (value) {
// @mutant ai/Model.ts :: Context.add(ModelName, modelName) => Context.add(ModelName, "other")
import * as EmbeddingModel from "effect/ai/EmbeddingModel"
import * as Model from "effect/ai/Model"
import * as Telemetry from "effect/ai/Telemetry"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Layer from "effect/Layer"
import * as References from "effect/References"
import type { Span } from "effect/Tracer"
import { check, World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const settle = <A, E>(effect: Effect.Effect<A, E>): Exit.Exit<A, E> => {
  const world = new World()
  const fiber = world.fork(Effect.provideService(effect, References.TracerEnabled, false))
  while (world.runTask(0) || world.runTimer()) {
    // Runs until nothing is left.
  }
  return fiber.pollUnsafe() ?? Exit.die("it hangs")
}

type Text = "a" | "bb" | "ccc"

/** Requests made together go to the provider at once, and each gets its own vector, by `embed` or by `embedMany`. */
export const embeds = (first: Text, second: Text, third: Text, count: 0 | 1 | 2 | 3, extra: -1 | 0 | 1) => {
  const inputs = [first, second, third].slice(0, count)
  let calls = 0
  const provider = EmbeddingModel.make({
    embedMany: ({ inputs }) =>
      Effect.sync(() => {
        calls++
        const results = inputs.map((input) => [input.length])
        if (extra === 1) results.push([9])
        if (extra === -1) results.pop()
        return { results, usage: { inputTokens: 7 } }
      })
  })
  const isValid = extra === 0 || count === 0
  const many = settle(Effect.flatMap(provider, (model) => model.embedMany(inputs)))
  check(Exit.isSuccess(many) === isValid, `embedMany ${inputs.join()} ${extra}`)
  if (Exit.isSuccess(many)) {
    check(
      many.value.embeddings.map(({ vector }) => vector.join()).join() === inputs.map((x) => x.length).join(),
      "many"
    )
    check(many.value.usage.inputTokens === (count === 0 ? undefined : 7), "usage")
  }
  calls = 0
  const each = settle(Effect.flatMap(
    provider,
    (model) => Effect.forEach(inputs, model.embed, { concurrency: "unbounded" })
  ))
  check(calls === (count === 0 ? 0 : 1), `${calls} calls for ${count} requests`)
  check(Exit.isSuccess(each) === isValid, `embed ${inputs.join()} ${extra}`)
  if (Exit.isSuccess(each)) {
    check(each.value.map(({ vector }) => vector.join()).join() === inputs.map((x) => x.length).join(), "each")
  }
}

type Value = "none" | "null" | "zero" | "false" | "empty" | "x"

/** Every attribute that has a value is written under its name in snake case, also zero, false and the empty text. */
export const writesAttributes = (first: Value, second: Value, isPiped: boolean) => {
  const written: Record<string, unknown> = {}
  const span = {
    attribute: (key: string, value: unknown) => {
      written[key] = value
    }
  } as unknown as Span
  const values = { none: undefined, null: null, zero: 0, false: false, empty: "", x: "x" }
  const valueOf = (value: Value) => values[value]
  const options = {
    request: { maxTokens: valueOf(first) },
    usage: { inputTokens: valueOf(second) },
    response: undefined
  } as unknown as Telemetry.GenAITelemetryAttributeOptions
  if (isPiped) Telemetry.addGenAIAnnotations(options)(span)
  else Telemetry.addGenAIAnnotations(span, options)
  const expected = [
    ...(first === "none" || first === "null" ? [] : [["gen_ai.request.max_tokens", valueOf(first)]]),
    ...(second === "none" || second === "null" ? [] : [["gen_ai.usage.input_tokens", valueOf(second)]])
  ]
  check(JSON.stringify(Object.entries(written)) === JSON.stringify(expected), JSON.stringify(written))
}

class Setting extends Context.Service<Setting, string>()("Setting") {}
class Answer extends Context.Service<Answer, string>()("Answer") {}

/** A model gives its service and its two names, and one that captured what it needs keeps it. */
export const namesModels = (setting: "one" | "two", isCaptured: boolean) => {
  const model = Model.make("provider", "name", Layer.effect(Answer, Setting))
  const names = Effect.all([Answer, Model.ProviderName, Model.ModelName])
  const exit = settle(
    Effect.gen(function*() {
      if (!isCaptured) return yield* Effect.provide(names, model)
      const captured = yield* model.captureRequirements
      return yield* names.pipe(Effect.provide(captured), Effect.provideService(Setting, "later"))
    }).pipe(Effect.provideService(Setting, setting))
  )
  check(Exit.isSuccess(exit) && exit.value.join() === `${setting},provider,name`, "names")
}
