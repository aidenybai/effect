/**
 * `ChatMarkdown.stream` ends with success although the last write died: a defect in the adapter's `edit` is dropped, so
 * the result says that the whole text is posted while the platform shows only the start of it. The docs say what
 * happens to errors of the platform, but nothing of defects, so this may be meant.
 *
 * Prints what the platform shows and what the result says was posted, which should be the same.
 */
import * as Chat from "effect/chat/Chat"
import * as ChatAdapter from "effect/chat/ChatAdapter"
import * as ChatMarkdown from "effect/chat/ChatMarkdown"
import * as ChatThread from "effect/chat/ChatThread"
import * as DateTime from "effect/DateTime"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Layer from "effect/Layer"
import * as Stream from "effect/Stream"

const thread = ChatThread.make("test", "1")
let shown = ""
const adapter = {
  descriptor: {
    platform: "test",
    capabilities: new Set(["edit"]),
    measure: (markdown: string) => markdown.length,
    limits: { messageLength: 100, filesPerMessage: 1, uploadBytes: 100, minWriteInterval: Duration.millis(10) }
  },
  post: (_: unknown, content: { readonly markdown: string }) =>
    Effect.sync(() => {
      shown = content.markdown
      return { id: "1", thread, timestamp: DateTime.makeUnsafe(0) }
    }),
  edit: () => Effect.die(new Error("a bug in the adapter"))
} as unknown as ChatAdapter.ChatAdapter

const deltas = Stream.make("Hello").pipe(
  Stream.concat(Stream.fromEffect(Effect.delay(Effect.succeed(" world"), 50)))
)
const exit = await Effect.runPromiseExit(
  ChatMarkdown.stream(thread, deltas).pipe(
    Effect.provide(ChatAdapter.layer(Effect.succeed(adapter)).pipe(Layer.provideMerge(Chat.layer)))
  )
)
const posted = Exit.isSuccess(exit) ? exit.value.parts.map((part) => part.text).join("") : undefined
console.log({ shown, posted })
process.exitCode = posted !== undefined && posted !== shown ? 1 : 0
