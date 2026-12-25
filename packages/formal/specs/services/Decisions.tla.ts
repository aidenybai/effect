// @mutant ai/DecisionModel.ts :: if (drift > sumTolerance) { => if (drift > 2) {
// @mutant ai/DecisionModel.ts :: probabilities[levels[i]] > probabilities[label] => probabilities[levels[i]] >= probabilities[label]
// @mutant ai/DecisionModel.ts :: rating < 0 || rating > levels.length - 1 => rating < 0 || rating > levels.length
// @mutant ai/DecisionModel.ts :: if (box.left > box.right || box.top > box.bottom) { => if (box.left > box.right) {
// @mutant ai/DecisionModel.ts :: refused.push(`"${key}"`) => firstUnanswered ??= outcome.failure
// @mutant ai/DecisionModel.ts :: references.set(key, reference) => void key
import * as Decision from "effect/ai/Decision"
import * as DecisionModel from "effect/ai/DecisionModel"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Random from "effect/Random"
import * as Result from "effect/Result"
import * as Schema from "effect/Schema"
import { check, World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

type Provide = (options: DecisionModel.ProviderOptions) => DecisionModel.ProviderResponse

const answersOf = (answers: Record<string, unknown>): Provide => () =>
  ({ answers, usage: { inputTokens: 1, outputTokens: 2 } }) as unknown as DecisionModel.ProviderResponse

const modelOf = (provide: Provide, probabilityPrecision?: number) =>
  DecisionModel.make({
    decide: (options) => Effect.sync(() => provide(options)),
    probabilityPrecision,
    supportsImages: true,
    supportsLocate: true
  })

const reasonOf = (outcome: Decision.Outcome<Decision.Any>) =>
  Result.isSuccess(outcome) ? "answered" : outcome.failure.reason

/** In percent, because tla-ts lists only integers. -2 stands for a probability that is left out. */
type Chance = 0 | 25 | 50 | 75 | 100 | -1 | 200 | -2

/** An answer that is passed on has a known label and a distribution over all the labels that sums to 1. */
export const classifies = (label: "a" | "b" | "x", a: Chance, b: Chance, precision: 0 | 1 | 6) => {
  const world = new World()
  const definition = Decision.make({
    input: Schema.String,
    decisions: { kind: Decision.classify({ instructions: "i", criteria: { a: null, b: null } }) }
  })
  const probabilities = { ...(a === -2 ? {} : { a: a / 100 }), ...(b === -2 ? {} : { b: b / 100 }) }
  const outcome = world.sync(Effect.flatMap(
    modelOf(answersOf({ kind: { _tag: "Classify", label, probabilities } }), precision),
    (model) => model.decideSettled(definition, { input: "text" })
  )).outcomes.kind
  const isChance = (value: Chance) => value >= 0 && value <= 100
  const total = (a + b) / 100
  // Each of the two may be off by half of its last digit.
  const isValid = label !== "x" && isChance(a) && isChance(b) && total > 0 &&
    Math.abs(total - 1) <= 10 ** -precision + 1e-6
  check(Result.isSuccess(outcome) === isValid, `${label} ${a} ${b} ${precision}: ${reasonOf(outcome)}`)
  if (Result.isFailure(outcome)) return check(outcome.failure.reason === "Invalid", outcome.failure.reason)
  const given = outcome.success.probabilities
  check(outcome.success.label === label && Math.abs(given.a + given.b - 1) <= 1e-6, `${given.a} ${given.b}`)
  check(Math.abs(given.a * total - a / 100) <= 1e-6, "in the same proportion")
}

/** The label of a rating is the first of the most likely levels, and the rating stays on the scale. */
export const rates = (
  halves: -1 | 0 | 3 | 4 | 5,
  lowQuarters: 0 | 1 | 2 | 4,
  middleQuarters: 0 | 1 | 2 | 4,
  // -1 is none.
  confidence: -1 | 0 | 1 | 2
) => {
  const world = new World()
  const [rating, low, middle] = [halves / 2, lowQuarters / 4, middleQuarters / 4]
  const high = 1 - low - middle
  const definition = Decision.make({
    input: Schema.String,
    decisions: { size: Decision.rate({ instructions: "i", criteria: ["low", "middle", "high"] }) }
  })
  const answer = {
    _tag: "Rate",
    rating,
    probabilities: { low, middle, high },
    ...(confidence === -1 ? {} : { confidence })
  }
  const outcome = world.sync(Effect.flatMap(
    modelOf(answersOf({ size: answer })),
    (model) => model.decideSettled(definition, { input: "text" })
  )).outcomes.size
  const isValid = rating >= 0 && rating <= 2 && high >= 0 && confidence !== 2
  check(Result.isSuccess(outcome) === isValid, `${rating} ${low} ${middle}: ${reasonOf(outcome)}`)
  if (Result.isFailure(outcome)) return
  const most = Math.max(low, middle, high)
  const label = low === most ? "low" : middle === most ? "middle" : "high"
  check(outcome.success.label === label, `${low} ${middle} ${high}: ${outcome.success.label}`)
  check(outcome.success.confidence === (confidence === -1 ? undefined : confidence), "confidence")
}

/** In halves of the picture. */
type Edge = 0 | 1 | 2 | 3

/** A box is inside the picture and its edges aren't crossed. */
export const locates = (left: Edge, top: Edge, right: Edge, bottom: Edge) => {
  const world = new World()
  const box = { left: left / 2, top: top / 2, right: right / 2, bottom: bottom / 2 }
  const definition = Decision.make({
    input: Schema.Struct({ photo: Decision.Image }),
    decisions: { where: Decision.locate({ image: "photo", instructions: "i" }) }
  })
  const outcome = world.sync(Effect.flatMap(
    modelOf(answersOf({ where: { _tag: "Locate", box } })),
    (model) => model.decideSettled(definition, { input: { photo: { mediaType: "image/png", data: "AA==" } } } as never)
  )).outcomes.where as Decision.Outcome<Decision.Any>
  const isValid = left <= right && right <= 2 && top <= bottom && bottom <= 2
  check(Result.isSuccess(outcome) === isValid, `${left} ${top} ${right} ${bottom}: ${reasonOf(outcome)}`)
}

type Kind = "answer" | "refusal" | "missing" | "wrong kind" | "wrong value"

const answerOf = (kind: Kind) => {
  switch (kind) {
    case "answer":
      return { _tag: "Probability", probability: 0.5 }
    case "refusal":
      return { _tag: "Refusal" }
    case "missing":
      return undefined
    case "wrong kind":
      return { _tag: "Classify", label: "a" }
    case "wrong value":
      return { _tag: "Probability", probability: 2 }
  }
}

const reasons = {
  "answer": "answered",
  "refusal": "Refused",
  "missing": "Missing",
  "wrong kind": "Invalid",
  "wrong value": "Invalid"
} as const

/**
 * `decideSettled` keeps the good answers next to the reasons of the others. `decide` gives all of them or fails, and
 * a refusal goes before the other reasons.
 */
export const settles = (first: Kind, second: Kind, third: Kind) => {
  const world = new World()
  const yes = Decision.probability({ instructions: "i" })
  const definition = Decision.make({ input: Schema.String, decisions: { a: yes, b: yes, constructor: yes } })
  const kinds = { a: first, b: second, constructor: third }
  const answers: Record<string, unknown> = Object.create(null)
  for (const [key, kind] of Object.entries(kinds)) {
    const answer = answerOf(kind)
    if (answer !== undefined) answers[key] = answer
  }
  const model = world.sync(modelOf(answersOf(answers)))
  const settled = world.sync(model.decideSettled(definition, { input: "text" }))
  for (const [key, kind] of Object.entries(kinds)) {
    const outcome = settled.outcomes[key as "a"]
    check(reasonOf(outcome) === reasons[kind], `${key} ${kind}: ${reasonOf(outcome)}`)
  }
  const exit = world.syncExit(model.decide(definition, { input: "text" }))
  const all = Object.values(kinds)
  check(Exit.isSuccess(exit) === all.every((kind) => kind === "answer"), all.join())
  if (Exit.isSuccess(exit)) return
  const reason = exit.cause.reasons[0]
  const tag = reason._tag === "Fail" ? reason.error.reason._tag : reason._tag
  check(tag === (all.includes("refusal") ? "ContentPolicyError" : "InvalidOutputError"), `${all.join()}: ${tag}`)
}

/** Each picture is sent once, and every place that had it has its reference. */
export const sendsImages = (first: "A" | "B", second: "A" | "B", third: "A" | "B" | "none") => {
  const world = new World()
  const image = (data: string) => ({ mediaType: "image/png", data })
  const definition = Decision.make({
    input: Schema.Struct({ one: Decision.Image, more: Schema.Array(Decision.Image) }),
    decisions: { ok: Decision.probability({ instructions: "i" }) }
  })
  let seen: DecisionModel.ProviderOptions | undefined
  const model = world.sync(modelOf((options) => {
    seen = options
    return answersOf({ ok: answerOf("answer") })(options)
  }))
  const data = { A: "AA==", B: "AAA=" }
  const more = third === "none" ? [second] : [second, third]
  let count = 0
  // Each reference is made of random bytes, so they differ.
  const random = { nextIntUnsafe: () => count++, nextDoubleUnsafe: () => (count++ % 256) / 256 }
  world.sync(
    model.decide(
      definition,
      { input: { one: image(data[first]), more: more.map((name) => image(data[name])) } } as never
    ).pipe(Effect.provideService(Random.Random, random))
  )
  const state = seen!.state as unknown as { readonly one: string; readonly more: ReadonlyArray<string> }
  const images = seen!.images!
  const places = [state.one, ...state.more]
  check(images.length === new Set([first, ...more]).size, `${images.length} pictures`)
  for (const [index, name] of [first, ...more].entries()) {
    const sent = images.filter(({ reference }) => reference === places[index])
    check(sent.length === 1 && sent[0].image.data === data[name], `place ${index}`)
  }
}
