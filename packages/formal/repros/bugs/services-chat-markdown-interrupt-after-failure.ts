/**
 * The docs of `ChatMarkdown.stream` say that "when the upstream fails or the call is interrupted, what was received is
 * written out [...] and left posted", and that a post in flight "is not cut off by the failure or the interrupt".
 * Each holds alone. When the upstream fails and the call is interrupted while it writes out the rest, the interrupt
 * stops that too: the text that waited is never written, and a post in flight is cut off.
 *
 * Prints what the platform shows after an interrupt alone, `Hello world`, and after a failure and then an interrupt,
 * `Hello`. Both should be `Hello world`.
 */
import * as Chat from "effect/chat/Chat"
import * as ChatAdapter from "effect/chat/ChatAdapter"
import * as ChatMarkdown from "effect/chat/ChatMarkdown"
import * as ChatThread from "effect/chat/ChatThread"
import * as DateTime from "effect/DateTime"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Stream from "effect/Stream"

const thread = ChatThread.make("test", "1")

const run = (hasFailure: boolean) => {
  let shown = ""
  const adapter = {
    descriptor: {
      platform: "test",
      capabilities: new Set(["edit"]),
      measure: (markdown: string) => markdown.length,
      limits: { messageLength: 100, filesPerMessage: 1, uploadBytes: 100, minWriteInterval: Duration.millis(200) }
    },
    post: (_: unknown, content: { readonly markdown: string }) =>
      Effect.sync(() => {
        shown = content.markdown
        return { id: "1", thread, timestamp: DateTime.makeUnsafe(0) }
      }),
    edit: (_: unknown, __: string, content: { readonly markdown: string }) =>
      Effect.sync(() => {
        shown = content.markdown
      })
  } as unknown as ChatAdapter.ChatAdapter
  const deltas = Stream.make("Hello").pipe(
    Stream.concat(Stream.fromEffect(Effect.delay(Effect.succeed(" world"), 50))),
    Stream.concat(hasFailure ? Stream.fail("the model went away") : Stream.never)
  )
  return Effect.gen(function*() {
    const fiber = yield* Effect.forkChild(ChatMarkdown.stream(thread, deltas))
    // The second write waits for its turn until 200 ms after the first.
    yield* Effect.sleep(100)
    yield* Fiber.interrupt(fiber)
    return shown
  }).pipe(Effect.provide(ChatAdapter.layer(Effect.succeed(adapter)).pipe(Layer.provideMerge(Chat.layer))))
}

const alone = await Effect.runPromise(run(false))
const afterFailure = await Effect.runPromise(run(true))
console.log({ alone, afterFailure })
process.exitCode = afterFailure === "Hello world" ? 0 : 1
