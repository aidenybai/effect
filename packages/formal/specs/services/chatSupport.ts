// @effect-diagnostics apiStabilityLeak:off
import * as Chat from "effect/chat/Chat"
import * as ChatAdapter from "effect/chat/ChatAdapter"
import * as ChatThread from "effect/chat/ChatThread"
import * as DateTime from "effect/DateTime"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Layer from "effect/Layer"

export const thread = ChatThread.make("p", "1")

export interface Content {
  readonly markdown: string
  readonly files?: ReadonlyArray<ChatAdapter.File> | undefined
}

/** A platform with the ops of `ops`, which measures the length of a message. */
export const platformOf = (
  options: {
    readonly length: number
    readonly capabilities: ReadonlyArray<"edit" | "nativeStream">
    readonly interval?: number
    readonly uploadBytes?: number
  },
  ops: Partial<ChatAdapter.ChatAdapter>
) => {
  const adapter = {
    descriptor: {
      platform: "p",
      capabilities: new Set(options.capabilities),
      measure: (markdown: string) => markdown.length,
      limits: {
        messageLength: options.length,
        filesPerMessage: 1,
        uploadBytes: options.uploadBytes ?? 1000,
        minWriteInterval: Duration.millis(options.interval ?? 0)
      }
    },
    ...ops
  } as unknown as ChatAdapter.ChatAdapter
  return ChatAdapter.layer(Effect.succeed(adapter)).pipe(Layer.provideMerge(Chat.layer))
}

const timestamp = DateTime.makeUnsafe(0)
export const postedAs = (id: string): ChatAdapter.Posted => ({ id, thread, timestamp })
