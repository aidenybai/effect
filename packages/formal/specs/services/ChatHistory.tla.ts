// @heap 10000
// @mutant ai/Chat.ts :: completed = Prompt.concat(completed, Prompt.fromResponseParts(round)) => void round
// @mutant ai/Chat.ts :: const semaphore = Semaphore.makeUnsafe(1) => const semaphore = Semaphore.makeUnsafe(2)
// @mutant ai/ResponseIdTracker.ts :: messages.slice(lastAssistantIndex + 1) => messages.slice(lastAssistantIndex)
import * as Chat from "effect/ai/Chat"
import * as IdGenerator from "effect/ai/IdGenerator"
import * as LanguageModel from "effect/ai/LanguageModel"
import type * as Prompt from "effect/ai/Prompt"
import type * as Response from "effect/ai/Response"
import * as ResponseIdTracker from "effect/ai/ResponseIdTracker"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

type Call = 1 | 2 | 3
const calls: ReadonlyArray<Call> = [1, 2, 3]
const streaming: Call = 2

const world = new World()

const textOf = (message: Prompt.Message) =>
  typeof message.content === "string"
    ? message.content
    : message.content.map((part) => part.type === "text" ? part.text : part.type).join("")

/** What the provider knows of each response: its prompt and its answer. */
let responses: ReadonlyArray<ReadonlyArray<string>> = []
let isFaithful = true
/** Answers the call that is being asked. */
let answer: ((parts: ReadonlyArray<Response.PartEncoded> | undefined) => void) | undefined = undefined as
  | ((parts: ReadonlyArray<Response.PartEncoded> | undefined) => void)
  | undefined
let fibers: ReadonlyArray<Fiber.Fiber<unknown, unknown> | undefined> = [undefined, undefined, undefined]
let saw: ReadonlyArray<number> = [0, 0, 0]
let isAsked: ReadonlyArray<boolean> = [false, false, false]

const ask = (options: LanguageModel.ProviderOptions) => {
  const { incrementalPrompt, previousResponseId, prompt } = options
  const texts = prompt.content.map(textOf)
  const seen = [
    ...(previousResponseId === undefined ? [] : responses[Number(previousResponseId)]),
    ...(incrementalPrompt ?? prompt).content.map(textOf)
  ]
  if (seen.join() !== texts.join()) isFaithful = false
  const call = Number(texts[texts.length - 1].slice(1))
  isAsked = isAsked.map((was, index) => was || index === call - 1)
  saw = saw.map((turns, index) => index === call - 1 ? texts.filter((text) => text.startsWith("q")).length - 1 : turns)
  return Effect.callback<Array<Response.PartEncoded>>((resume) => {
    answer = (parts) => {
      answer = undefined
      resume(parts === undefined ? Effect.die("lost") : Effect.succeed([...parts]))
      if (parts !== undefined) responses = [...responses, [...texts, `a${call}`]]
    }
    return Effect.sync(() => {
      answer = undefined
    })
  })
}

const model = world.sync(LanguageModel.make({
  generateText: ask,
  streamText: (options) =>
    Stream.unwrap(Effect.map(ask(options), (parts) => Stream.fromIterable(parts as Array<Response.StreamPartEncoded>)))
}))
const tracker = world.sync(ResponseIdTracker.make)
const chat = world.sync(Chat.empty)

const provide = <A, E>(effect: Effect.Effect<A, E, LanguageModel.LanguageModel>) =>
  effect.pipe(
    Effect.provideService(LanguageModel.LanguageModel, model),
    Effect.provideService(ResponseIdTracker.ResponseIdTracker, tracker),
    Effect.provideService(IdGenerator.IdGenerator, { generateId: () => Effect.succeed("id") })
  )

const getTurns = () => chat.history.ref.current.content.map(textOf)

export const call = (id: Call) => {
  // The first and the third call are alike, so one order is enough.
  if (fibers[id - 1] !== undefined || (id === 3 && fibers[0] === undefined)) return
  const prompt = `q${id}`
  const fiber = world.fork(
    id === streaming
      ? provide(Stream.runDrain(chat.streamText({ prompt })))
      : provide(Effect.asVoid(chat.generateText({ prompt })))
  )
  fibers = fibers.map((other, index) => index === id - 1 ? fiber : other)
}

/** @fair */
export const respond = () => {
  if (answer === undefined) return
  const call = calls.find((id) => getPhase(id) === "asking")
  const metadata = {
    type: "response-metadata",
    id: String(responses.length),
    modelId: undefined,
    timestamp: undefined
  } as const
  answer(
    call === streaming
      ? [
        metadata,
        { type: "text-start", id: "t" },
        { type: "text-delta", id: "t", delta: `a${call}` },
        { type: "text-end", id: "t" }
      ] as never
      : [metadata, { type: "text", text: `a${call}` }]
  )
}

export const fail = () => {
  answer?.(undefined)
}

let isInterrupted = false

export const interrupt = (id: Call) => {
  if (isInterrupted || fibers[id - 1] === undefined || fibers[id - 1]!.pollUnsafe() !== undefined) return
  isInterrupted = true
  fibers[id - 1]?.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

const getPlace = (id: Call) => getTurns().filter((text) => text.startsWith("q")).indexOf(`q${id}`) + 1

const getPhase = (id: Call) => {
  if (getPlace(id) !== 0 || fibers[id - 1]?.pollUnsafe() !== undefined) return "over"
  return isAsked[id - 1] ? "asking" : "new"
}

/** The provider gets the whole conversation, even when it's asked to go on from its own last response. */
export const tellsAll = () => isFaithful

/**
 * Every question is followed by its answer. A stream that was cut off may have none, even if it was never asked:
 * `services-chat-stream-interrupt-waits`.
 */
export const keepsPairs = () => {
  const turns = getTurns()
  return turns.every((text, index) =>
    text.startsWith("q")
      ? turns[index + 1] === text.replace("q", "a") || text === `q${streaming}`
      : turns[index - 1] === text.replace("a", "q")
  )
}

/** A call that succeeds leaves its answer. */
export const keepsAnswers = () =>
  calls.every((id) => fibers[id - 1]?.pollUnsafe()?._tag !== "Success" || getTurns().includes(`a${id}`))

/** @refines ./ChatHistoryThree.tla */
export const spec = () => ({
  phase: calls.map(getPhase),
  size: getTurns().filter((text) => text.startsWith("q")).length,
  place: calls.map(getPlace),
  saw: calls.map((id, index) => !isAsked[index] && getPlace(id) !== 0 ? getPlace(id) - 1 : saw[index])
})
