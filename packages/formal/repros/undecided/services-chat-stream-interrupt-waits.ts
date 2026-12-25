/**
 * Calls to one `Chat` take turns. `streamText` takes its turn where it can't be interrupted, unlike `generateText`.
 * Interrupting one that still waits for its turn takes as long as the call before it, and then its question gets into
 * the history although the model was never asked. No doc, type or test says what an interrupt does while it waits.
 *
 * Prints that the interrupt took 200 ms and `[ "user", "assistant", "user" ]`. With `generateText` as the second call
 * the interrupt is immediate and the history has no third message.
 */
import * as Chat from "effect/ai/Chat"
import * as LanguageModel from "effect/ai/LanguageModel"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Ref from "effect/Ref"
import * as Stream from "effect/Stream"

let asked = 0
const program = Effect.gen(function*() {
  const model = yield* LanguageModel.make({
    generateText: () => {
      asked++
      return Effect.delay(Effect.succeed([{ type: "text", text: "First answer" }]), 200)
    },
    streamText: () => {
      asked++
      return Stream.empty
    }
  })
  return yield* Effect.gen(function*() {
    const chat = yield* Chat.empty
    const first = yield* Effect.forkChild(chat.generateText({ prompt: "First question" }))
    yield* Effect.sleep(10)
    const second = yield* Effect.forkChild(Stream.runDrain(chat.streamText({ prompt: "Second question" })))
    yield* Effect.sleep(10)
    const start = Date.now()
    yield* Fiber.interrupt(second)
    const time = Date.now() - start
    yield* Fiber.join(first)
    yield* Effect.sleep(10)
    return { roles: (yield* Ref.get(chat.history)).content.map((message) => message.role), time }
  }).pipe(Effect.provideService(LanguageModel.LanguageModel, model))
})

const { roles, time } = await Effect.runPromise(program)
console.log(`The interrupt took ${time} ms, the model was asked ${asked} time(s)`, roles)
if (time > 100 || roles.length > 2) process.exitCode = 1
