// @mutant chat/ChatMarkdown.ts :: if (last || error.retry === "denied") failChat(error) => if (error.retry === "denied") failChat(error)
// @mutant chat/ChatMarkdown.ts :: if (part.confirmed === end && part.markdown === markdown) return Effect.void => if (part.confirmed > 0) return Effect.void
// @mutant chat/ChatMarkdown.ts :: from = Math.max(part.confirmed, part.uncertain) => from = part.confirmed
import * as ChatError from "effect/chat/ChatError"
import * as ChatMarkdown from "effect/chat/ChatMarkdown"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Option from "effect/Option"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { type Content, platformOf, postedAs, thread } from "./chatSupport.ts"

const length = 2

const world = new World()

let arrived = 0
let upstream: "open" | "done" | "failed" = "open" as "open" | "done" | "failed"
/** Gives upstream's next chunk, its end, or its failure. */
let give: ((chunk: Effect.Effect<string | undefined, string>) => void) | undefined = undefined as
  | ((chunk: Effect.Effect<string | undefined, string>) => void)
  | undefined
let shown = ""
let posts = 0
let edits = 0
let sending: string | undefined = undefined as string | undefined
let settle: ((exit: Effect.Effect<void, ChatError.ChatError>) => void) | undefined = undefined as
  | ((exit: Effect.Effect<void, ChatError.ChatError>) => void)
  | undefined
let isTogether = true
let isInterrupted = false
let hasFailed = false

/** Sends a message, which lands when the model says so. */
const request = (markdown: string) =>
  Effect.callback<void, ChatError.ChatError>((resume) => {
    if (sending !== undefined) isTogether = false
    sending = markdown
    settle = (effect) => {
      sending = undefined
      settle = undefined
      resume(effect)
    }
    return Effect.sync(() => {
      sending = undefined
      settle = undefined
    })
  })

const layer = platformOf({ length: 10, capabilities: ["edit"] }, {
  post: (_, content: Content) =>
    Effect.suspend(() => {
      posts++
      return Effect.as(request(content.markdown), postedAs("1"))
    }),
  edit: (_, __, content: Content) =>
    Effect.suspend(() => {
      edits++
      return request(content.markdown)
    })
})

const next = Effect.callback<string | undefined, string>((resume) => {
  give = (chunk) => {
    give = undefined
    resume(chunk)
  }
  return Effect.sync(() => {
    give = undefined
  })
})

const deltas: Stream.Stream<string, string> = Stream.fromEffectRepeat(next).pipe(
  Stream.takeWhile((chunk): chunk is string => chunk !== undefined)
)

const fiber: Fiber.Fiber<ChatMarkdown.Result, ChatMarkdown.ChatMarkdownError<string>> = world.fork(
  ChatMarkdown.stream(thread, deltas).pipe(Effect.provide(layer))
)

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

export const arrive = () => {
  if (give === undefined || arrived === length) return
  give(Effect.succeed("ab"[arrived]))
  arrived++
}

/** @fair */
export const end = () => {
  if (give === undefined) return
  upstream = "done"
  give(Effect.succeed(undefined))
}

export const breakOff = () => {
  if (give === undefined) return
  upstream = "failed"
  give(Effect.fail("gone"))
}

/** @fair */
export const land = () => {
  if (settle === undefined) return
  shown = sending!
  settle(Effect.void)
}

/** A write fails at most once: before it leaves, or with no answer, when it may have landed. */
export const fail = (kind: "retry" | "uncertain" | "landed") => {
  if (settle === undefined || hasFailed) return
  hasFailed = true
  if (kind === "landed") shown = sending!
  settle(Effect.fail(
    new ChatError.ChatError({
      platform: "p",
      op: "edit",
      reason: new ChatError.Transport({ retry: kind === "retry" ? "retry" : "uncertain" })
    })
  ))
}

export const interrupt = () => {
  if (isInterrupted || fiber.pollUnsafe() !== undefined) return
  isInterrupted = true
  fiber.interruptUnsafe()
}

const input = () => "ab".slice(0, arrived)

/** One message, one write at a time, and nothing on the platform that upstream didn't say. */
export const writesInTurn = () => isTogether && posts <= 1 && input().startsWith(shown)

/** A result means that all of it is there. An error splits the input into what is there, what may be, and the rest. */
export const saysWhatHappened = () => {
  const exit = fiber.pollUnsafe()
  if (exit === undefined) return true
  if (exit._tag === "Success") {
    const parts = exit.value.parts
    return upstream === "done" && shown === input() && parts.map((part) => part.text).join("") === shown
  }
  const error = Option.getOrUndefined(Option.fromUndefinedOr(
    exit.cause.reasons.flatMap((reason) => reason._tag === "Fail" ? [reason.error] : [])[0]
  ))
  if (error === undefined) return isInterrupted
  const posted = error.posted.map((part) => part.text).join("")
  const uncertain = error.uncertain ?? ""
  return posted + uncertain + error.remaining === input() &&
    shown.startsWith(posted) && (posted + uncertain).startsWith(shown)
}

/** A reply that is over leaves no write behind. */
export const endsClean = () => fiber.pollUnsafe() === undefined || sending === undefined

/** @eventually */
export const settles = () => fiber.pollUnsafe() !== undefined

/**
 * What arrived before a failure or an interrupt is still written, unless a write failed. An interrupt after a failure
 * drops it: services-chat-markdown-interrupt-after-failure.
 */
export const keepsWhatArrived = () =>
  fiber.pollUnsafe() === undefined || hasFailed || (isInterrupted && upstream === "failed") || shown === input()
