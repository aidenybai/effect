// @heap 10000
// @mutant ai/Prompt.ts :: : toolCallIds.has(part.id) => : !toolCallIds.has(part.id)
// @mutant ai/Prompt.ts :: if (active.text.length > 0) { => if (active.text.length > 1) {
// @mutant ai/Tokenizer.ts :: if (tokens.length > maxTokens) { => if (tokens.length >= maxTokens) {
// @mutant ai/IdGenerator.ts :: if (alphabet.includes(separator)) { => if (alphabet === separator) {
// @mutant ai/Toolkit.ts :: preliminary: true => preliminary: false
import * as IdGenerator from "effect/ai/IdGenerator"
import * as Prompt from "effect/ai/Prompt"
import type * as Response from "effect/ai/Response"
import * as Tokenizer from "effect/ai/Tokenizer"
import * as Tool from "effect/ai/Tool"
import * as Toolkit from "effect/ai/Toolkit"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Random from "effect/Random"
import * as Schema from "effect/Schema"
import * as Stream from "effect/Stream"
import { check, World } from "../../src/World.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const world = new World()

const show = (prompt: Prompt.Prompt) =>
  prompt.content.map((message) =>
    typeof message.content === "string"
      ? `${message.role}:${message.content}`
      : `${message.role}:${
        message.content.map((part) =>
          part.type === "text" || part.type === "reasoning"
            ? `${part.type}(${part.text})`
            : part.type === "tool-call" || part.type === "tool-result"
            ? `${part.type}(${part.id})`
            : part.type
        ).join("+")
      }`
  ).join(" ")

const parts = (value: ReadonlyArray<unknown>) =>
  value.map((part) => ({ metadata: {}, ...(part as object) })) as unknown as ReadonlyArray<Response.AnyPart>

type Text = "" | "a" | "bc"

/** An answer that comes in pieces gives the same prompt as the whole one, even when two blocks come at once. */
export const streamsLikeWhole = (first: Text, second: Text, third: Text, isMixed: boolean) => {
  const start = [{ type: "text-start", id: "1" }, { type: "text-start", id: "2" }]
  const deltas = isMixed
    ? [{ id: "2", delta: third }, { id: "1", delta: first }, { id: "1", delta: second }]
    : [{ id: "1", delta: first }, { id: "1", delta: second }, { id: "2", delta: third }]
  const end = isMixed
    ? [{ type: "text-end", id: "2" }, { type: "text-end", id: "1" }]
    : [{ type: "text-end", id: "1" }, { type: "text-end", id: "2" }]
  const streamed = Prompt.fromResponseParts(
    parts([...start, ...deltas.map((delta) => ({ type: "text-delta", ...delta })), ...end])
  )
  const whole = Prompt.fromResponseParts(parts([{ type: "text", text: first + second }, { type: "text", text: third }]))
  check(show(streamed) === show(whole), `${show(streamed)} is ${show(whole)}`)
}

/** A cut stream keeps the text it got, but not its reasoning, which a provider wouldn't take back. */
export const keepsPartialText = (text: Text, isReasoning: boolean) => {
  const kind = isReasoning ? "reasoning" : "text"
  const cut = Prompt.fromResponseParts(
    parts([{ type: `${kind}-start`, id: "1" }, { type: `${kind}-delta`, id: "1", delta: text }])
  )
  check(show(cut) === (isReasoning || text === "" ? "" : `assistant:text(${text})`), show(cut))
}

type Step = "text" | "call" | "result" | "preliminary" | "earlier"

/** Results follow the calls that they answer, and the results of earlier calls come first. */
export const ordersTools = (first: Step, second: Step, third: Step) => {
  const steps = [first, second, third]
  const result = { type: "tool-result", name: "t", isFailure: false, encodedResult: 1, preliminary: false }
  const prompt = show(Prompt.fromResponseParts(parts(steps.map((step, index) => {
    switch (step) {
      case "text":
        return { type: "text", text: String(index) }
      case "call":
        return { type: "tool-call", id: `c${index}`, name: "t", params: {} }
      case "result":
        return { ...result, id: `c${steps.indexOf("call")}` }
      case "preliminary":
        return { ...result, id: `c${steps.indexOf("call")}`, preliminary: true }
      case "earlier":
        return { ...result, id: "old" }
    }
  }))))
  const pick = (matches: (step: Step) => boolean, print: (index: number) => string) =>
    steps.flatMap((step, index) => matches(step) ? [print(index)] : []).join("+")
  const hasCall = steps.includes("call")
  const early = pick(
    (step) => step === "earlier" || (step === "result" && !hasCall),
    (index) => `tool-result(${steps[index] === "earlier" ? "old" : "c-1"})`
  )
  const said = pick(
    (step) => step === "text" || step === "call",
    (index) => steps[index] === "text" ? `text(${index})` : `tool-call(c${index})`
  )
  const late = pick((step) => step === "result" && hasCall, () => `tool-result(c${steps.indexOf("call")})`)
  const expected = [
    early && `tool:${early}`,
    said && `assistant:${said}`,
    late && `tool:${late}`
  ].filter((text) => text !== "").join(" ")
  check(prompt === expected, `${prompt} is ${expected}`)
}

const cached = new Map<string, Prompt.Message>()
const message = (text: string) => {
  if (!cached.has(text)) cached.set(text, Prompt.userMessage({ content: [Prompt.textPart({ text })] }))
  return cached.get(text)!
}
const promptOf = (count: number, name: string) =>
  Prompt.fromMessages(Array.from({ length: count }, (_, index) => message(name + index)))

export const concatenates = (a: 0 | 1 | 2, b: 0 | 1 | 2, c: 0 | 1) => {
  const [x, y, z] = [promptOf(a, "x"), promptOf(b, "y"), promptOf(c, "z")]
  const left = Prompt.concat(Prompt.concat(x, y), z)
  const right = Prompt.concat(x, Prompt.concat(y, z))
  check(left.content.length === a + b + c, "every message stays")
  // A `ResponseIdTracker` knows messages by their identity.
  check(left.content.every((message, index) => message === right.content[index]), "concat is associative")
}

/** A prompt has one system message once it's set, and setting it again replaces it. */
export const setsSystem = (count: 0 | 1 | 2, first: Text, second: Text) => {
  const once = Prompt.setSystem(promptOf(count, "x"), first)
  const twice = Prompt.setSystem(once, second)
  check(show(twice) === show(Prompt.setSystem(promptOf(count, "x"), second)), show(twice))
  check(twice.content.filter((message) => message.role === "system").length === 1, "one system message")
}

/** Keeps the longest end of a prompt that fits. Every message costs its length, and one between two of them. */
export const truncates = (count: 0 | 1 | 2 | 3, first: Text, second: Text, third: Text, limit: 0 | 1 | 2 | 3 | 4) => {
  const texts = [first, second, third].slice(0, count)
  const getCost = (texts: ReadonlyArray<string>) => texts.join("-").length
  const tokenizer = Tokenizer.make({
    tokenize: (prompt) =>
      Effect.succeed(
        Array.from({ length: getCost(prompt.content.map((message) => textOf(message))) }, () => 0)
      )
  })
  const all = texts.map((text) => Prompt.userMessage({ content: [Prompt.textPart({ text })] }))
  const kept = world.sync(tokenizer.truncate(Prompt.fromMessages(all), limit)).content
  check(kept.every((message, index) => message === all[count - kept.length + index]), "keeps the end")
  check(kept.length === 0 || getCost(kept.map(textOf)) <= limit, "what it keeps fits")
  check(kept.length === count || getCost(texts.slice(count - kept.length - 1)) > limit, "one more wouldn't fit")
}

const textOf = (message: Prompt.Message) =>
  typeof message.content === "string"
    ? message.content
    : message.content.map((part) => part.type === "text" ? part.text : "").join("")

/** An ID has the asked length and letters, and can be cut from its prefix. */
export const generatesIds = (
  size: 1 | 2 | 3,
  prefix: "id" | "a" | undefined,
  separator: "_" | "a" | "-",
  tenths: 0 | 5 | 9
) => {
  const exit = world.syncExit(
    Effect.flatMap(
      IdGenerator.make({ alphabet: "ab", prefix, separator, size }),
      (generator) => generator.generateId()
    ).pipe(Effect.provideService(Random.Random, { nextDoubleUnsafe: () => tenths / 10, nextIntUnsafe: () => 0 }))
  )
  if (separator === "a") return check(Exit.isFailure(exit), "a separator from the alphabet is an error")
  if (!Exit.isSuccess(exit)) return check(false, "an ID")
  const letters = prefix === undefined ? exit.value : exit.value.slice(prefix.length + 1)
  check(prefix === undefined || exit.value.startsWith(prefix + separator), exit.value)
  check(letters === (tenths === 0 ? "a" : "b").repeat(size), exit.value)
}

const counting = Tool.make("Count", { parameters: Schema.Struct({ to: Schema.Number }), success: Schema.Number })
const failing = Tool.make("Fail", { success: Schema.Number, failure: Schema.String, failureMode: "return" })
const toolkit = Toolkit.make(counting, failing)
const handlers = world.sync(
  toolkit.pipe(Effect.provide(toolkit.toLayer({
    Count: Effect.fnUntraced(function*({ to }, context) {
      for (let i = 0; i < to; i++) yield* context.preliminary(i)
      return to
    }),
    Fail: () => Effect.fail("no")
  })))
)

/** A tool gives its preliminary results in order and then one final result. */
export const handlesTools = (to: 0 | 1 | 2) => {
  const results = world.sync(Stream.runCollect(Stream.unwrap(handlers.handle("Count", { to }))))
  check(
    results.map((result) => result.result).join() === Array.from({ length: to + 1 }, (_, i) => i).join(),
    "in order"
  )
  check(results.every((result, index) => result.preliminary === index < to), "only the last one is final")
}

/** A model that asks for something else gets an error, and one that `failureMode` allows to is told. */
export const rejectsTools = (name: "Count" | "Fail" | "constructor" | "Other") => {
  const exit = world.syncExit(Stream.runCollect(Stream.unwrap(handlers.handle(name as "Fail", {} as never))))
  if (name === "Fail") {
    check(Exit.isSuccess(exit) && exit.value.length === 1 && exit.value[0].isFailure, "the failure is a result")
  } else {
    const tag = name === "Count" ? "ToolParameterValidationError" : "ToolNotFoundError"
    check(Exit.isFailure(exit) && String(JSON.stringify(exit.cause)).includes(tag), tag)
  }
}
