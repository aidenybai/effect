/**
 * `ChatMarkdownError` promises that the `text` of `posted`, then `uncertain`, then `remaining` is the input, "with
 * nothing in two of them". When the upstream fails after a message was filled and only blank text followed, that text
 * is in the last posted part and in `remaining`, so a caller that goes on from `remaining` repeats it.
 */
import * as Chat from "effect/chat/Chat"
import * as ChatAdapter from "effect/chat/ChatAdapter"
import * as ChatMarkdown from "effect/chat/ChatMarkdown"
import * as ChatThread from "effect/chat/ChatThread"
import * as DateTime from "effect/DateTime"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Layer from "effect/Layer"
import * as Stream from "effect/Stream"

const thread = ChatThread.make("test", "1")
let count = 0
const adapter = {
  descriptor: {
    platform: "test",
    capabilities: new Set(["edit"]),
    measure: (markdown: string) => markdown.length,
    limits: { messageLength: 5, filesPerMessage: 1, uploadBytes: 100, minWriteInterval: Duration.zero }
  },
  post: () => Effect.sync(() => ({ id: String(++count), thread, timestamp: DateTime.makeUnsafe(0) })),
  edit: () => Effect.void
} as unknown as ChatAdapter.ChatAdapter

const input = ["Hello", "\n"]
const deltas = Stream.fromIterable(input).pipe(
  Stream.tap(() => Effect.sleep(10)),
  Stream.concat(Stream.fromEffect(Effect.sleep(50)).pipe(Stream.drain)),
  Stream.concat(Stream.fail("the model went away"))
)

const error = await Effect.runPromise(
  Effect.flip(ChatMarkdown.stream(thread, deltas)).pipe(
    Effect.provide(ChatAdapter.layer(Effect.succeed(adapter)).pipe(Layer.provideMerge(Chat.layer)))
  )
)
const posted = error.posted.map((part) => part.text).join("")
console.log({ input: input.join(""), posted, uncertain: error.uncertain ?? "", remaining: error.remaining })
process.exitCode = posted + (error.uncertain ?? "") + error.remaining === input.join("") ? 0 : 1
