/**
 * `ChatMarkdown.post` cuts long text at block boundaries, and its source says of blank text that "it can't be posted
 * alone". The Telegram adapter of this repository refuses such a message with `empty_message`, which fails the whole
 * call. Text that starts with an empty line is cut right after that line when its first paragraph doesn't fit, so the
 * first message is blank.
 *
 * Prints `[ "\n", "Hello ", "world" ]`. Every message should have some text.
 */
import * as Chat from "effect/chat/Chat"
import * as ChatAdapter from "effect/chat/ChatAdapter"
import * as ChatMarkdown from "effect/chat/ChatMarkdown"
import * as ChatThread from "effect/chat/ChatThread"
import * as DateTime from "effect/DateTime"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Layer from "effect/Layer"

const thread = ChatThread.make("test", "1")
const messages: Array<string> = []
const adapter = {
  descriptor: {
    platform: "test",
    capabilities: new Set(),
    measure: (markdown: string) => markdown.length,
    limits: { messageLength: 8, filesPerMessage: 1, uploadBytes: 100, minWriteInterval: Duration.zero }
  },
  post: (_: unknown, content: { readonly markdown: string }) =>
    Effect.sync(() => ({ id: String(messages.push(content.markdown)), thread, timestamp: DateTime.makeUnsafe(0) }))
} as unknown as ChatAdapter.ChatAdapter

await Effect.runPromise(
  ChatMarkdown.post(thread, "\nHello world").pipe(
    Effect.provide(ChatAdapter.layer(Effect.succeed(adapter)).pipe(Layer.provideMerge(Chat.layer)))
  )
)
console.log(messages)
process.exitCode = messages.some((message) => message.trim() === "") ? 1 : 0
