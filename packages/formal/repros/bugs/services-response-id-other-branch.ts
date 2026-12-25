/**
 * A `ResponseIdTracker` "prepares a shorter prompt when a later call extends the same conversation": it returns the ID
 * of a response and only "the messages added after that response". It remembers one ID for each message, the newest.
 * When two chats go on from the same history, or the last question is asked again in other words, the second one gets
 * the ID of the first one's response. The provider then also sees the question and the answer of the other branch.
 * `OpenAiClient.layerWebSocketMode` shares one tracker between all the chats that use it, so chats of different users
 * that begin with the same messages, such as a constant list of examples, can read each other.
 *
 * Prints `[ "Plan a trip", "To where?", "Rome, my address is 1 Main St", "Ok", "Oslo" ]`. "Rome" and "Ok" belong to
 * the other chat, and shouldn't be there.
 */
import * as Chat from "effect/ai/Chat"
import * as LanguageModel from "effect/ai/LanguageModel"
import type * as Prompt from "effect/ai/Prompt"
import * as ResponseIdTracker from "effect/ai/ResponseIdTracker"
import * as Effect from "effect/Effect"
import * as Ref from "effect/Ref"
import * as Stream from "effect/Stream"

const textOf = (message: Prompt.Message) =>
  typeof message.content === "string"
    ? message.content
    : message.content.map((part) => part.type === "text" ? part.text : "").join("")

/** What the provider knows of each response: the prompt that led to it, and its answer. */
const responses = new Map<string, ReadonlyArray<string>>()
let seen: ReadonlyArray<string> = []
const answers = ["To where?", "Ok", "Ok"]

const program = Effect.gen(function*() {
  const model = yield* LanguageModel.make({
    generateText: ({ incrementalPrompt, previousResponseId, prompt }) =>
      Effect.sync(() => {
        seen = [
          ...(previousResponseId === undefined ? [] : responses.get(previousResponseId)!),
          ...(incrementalPrompt ?? prompt).content.map(textOf)
        ]
        const id = `response-${responses.size + 1}`
        const text = answers[responses.size]
        responses.set(id, [...seen, text])
        return [
          { type: "response-metadata", id, modelId: undefined, timestamp: undefined },
          { type: "text", text }
        ]
      }),
    streamText: () => Stream.empty
  })
  const tracker = yield* ResponseIdTracker.make
  yield* Effect.gen(function*() {
    const chat = yield* Chat.empty
    yield* chat.generateText({ prompt: "Plan a trip" })
    const other = yield* Chat.fromPrompt(yield* Ref.get(chat.history))
    yield* chat.generateText({ prompt: "Rome, my address is 1 Main St" })
    yield* other.generateText({ prompt: "Oslo" })
  }).pipe(
    Effect.provideService(LanguageModel.LanguageModel, model),
    Effect.provideService(ResponseIdTracker.ResponseIdTracker, tracker)
  )
})

await Effect.runPromise(program)
console.log(seen)
if (seen.includes("Ok")) process.exitCode = 1
