// @mutant chat/Chat.ts :: void adapters.set(adapter.descriptor.platform, adapter) => void adapters.set("other", adapter)
// @mutant chat/ChatThread.ts :: const index = value.indexOf(":") => const index = value.lastIndexOf(":")
// @mutant chat/ChatHandler.ts :: if (!deliverSelf && event._tag === "MessageCreated" && event.message.author.isSelf) { => if (event._tag === "MessageCreated" && event.message.author.isSelf) {
// @mutant chat/ChatAdapter.ts :: error.retry === "retry" && attempt < maxRetries, => attempt < maxRetries,
// @mutant chat/ChatEvent.ts :: return `stop/${ChatThread.toString(event.thread)}/${event.id}` => return `stop/${event.id}`
import * as Chat from "effect/chat/Chat"
import * as ChatAdapter from "effect/chat/ChatAdapter"
import * as ChatError from "effect/chat/ChatError"
import * as ChatEvent from "effect/chat/ChatEvent"
import * as ChatHandler from "effect/chat/ChatHandler"
import * as ChatThread from "effect/chat/ChatThread"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Layer from "effect/Layer"
import * as Option from "effect/Option"
import { check, World } from "../../src/World.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

type Platform = "a" | "b"
type Text = "" | "a" | ":" | "a:" | ":a" | "a:b:c"

/** A thread comes back from its string, whatever its ID holds. A platform with a colon couldn't. */
export const threadsRoundTrip = (platform: "" | "a" | "ab", id: Text) => {
  const thread = ChatThread.make(platform, id)
  const parsed = ChatThread.fromString(ChatThread.toString(thread))
  if (platform === "" || id === "") return check(Option.isNone(parsed), "an empty part isn't an address")
  check(Option.isSome(parsed) && ChatThread.equals(parsed.value, thread), ChatThread.toString(thread))
}

/** What parses prints as it was. */
export const stringsRoundTrip = (first: Text, second: Text) => {
  const parsed = ChatThread.fromString(first + second)
  if (Option.isSome(parsed)) check(ChatThread.toString(parsed.value) === first + second, first + second)
}

const makeError = (reason: ChatError.ChatError["reason"]) =>
  new ChatError.ChatError({ platform: "a", op: "post", reason })

const adapterOf = (platform: string, name: string, length = 3) =>
  ({
    descriptor: { platform, name, measure: (markdown: string) => markdown.length, limits: { messageLength: length } },
    getThread: () => Effect.succeed(name),
    getUser: (id: string) => Effect.succeed(name + id)
  }) as unknown as ChatAdapter.ChatAdapter

/** Every call goes to the last adapter that was registered for its platform, and to no other. */
export const routes = (first: Platform, second: Platform, asked: Platform, isUser: boolean) => {
  const world = new World()
  const exit = world.syncExit(
    Effect.gen(function*() {
      const registry = yield* ChatAdapter.Registry
      yield* registry.register(adapterOf(first, "1"))
      yield* registry.register(adapterOf(second, "2"))
      const chat = yield* Chat.Chat
      return isUser ? yield* chat.getUser(asked, "") : yield* chat.getThread(ChatThread.make(asked, "x"))
    }).pipe(Effect.provide(Chat.layer))
  )
  const expected = asked === second ? "2" : asked === first ? "1" : undefined
  if (expected !== undefined) {
    return check(Exit.isSuccess(exit) && String(exit.value) === expected, `goes to ${expected}`)
  }
  const error = Exit.findErrorOption(exit)
  check(Option.isSome(error) && error.value.reason._tag === "NoAdapter" && error.value.platform === asked, "NoAdapter")
}

/** An event reaches the consumer once, in a scope of its own that has closed by the end. Own messages don't. */
export const handles = (isSelf: boolean, deliverSelf: boolean | undefined, isMessage: boolean, isRefused: boolean) => {
  const world = new World()
  const log: Array<string> = []
  const event = {
    _tag: isMessage ? "MessageCreated" : "StopRequested",
    thread: ChatThread.make("a", "x"),
    message: { author: { isSelf } }
  } as unknown as ChatEvent.ChatEvent
  const layer = ChatHandler.layer(
    () =>
      Effect.gen(function*() {
        log.push("handled")
        yield* Effect.addFinalizer(() => Effect.sync(() => log.push("closed")))
        if (isRefused) return yield* Effect.fail(new ChatHandler.NotAccepted())
      }),
    { deliverSelf }
  )
  const exit = world.syncExit(
    Effect.flatMap(ChatHandler.ChatHandler, (handler) => handler.handle(event)).pipe(Effect.provide(layer))
  )
  const isDropped = isMessage && isSelf && deliverSelf !== true
  check(log.join() === (isDropped ? "" : "handled,closed"), log.join())
  check(Exit.isSuccess(exit) === (isDropped || !isRefused), "a refusal reaches the adapter")
}

type Outcome = "ok" | "retry" | "after" | "uncertain" | "denied"

const outcomeOf = (outcome: Outcome) => {
  switch (outcome) {
    case "ok":
      return Effect.void
    case "retry":
      return Effect.fail(makeError(new ChatError.Transport({ retry: "retry" })))
    case "after":
      return Effect.fail(makeError(new ChatError.RateLimited({ retryAfter: Duration.millis(7) })))
    case "uncertain":
      return Effect.fail(makeError(new ChatError.Transport({ retry: "uncertain" })))
    case "denied":
      return Effect.fail(makeError(new ChatError.Forbidden({})))
  }
}

/** Only what surely didn't land goes out again, after the wait that the platform asked for, and at most four times. */
export const retries = (first: Outcome, second: Outcome, third: Outcome, last: Outcome, isDisabled: boolean) => {
  const world = new World()
  const outcomes = [first, second, third, last]
  let calls = 0
  const request = ChatAdapter.retrySafe(Effect.suspend(() => outcomeOf(outcomes[calls++])))
  const fiber = world.fork(isDisabled ? Chat.withoutRetries(request) : request)
  while (world.runTask(0) || world.runTimer()) {
    // Runs until nothing is left.
  }
  const canRetry = (outcome: Outcome) => outcome === "retry" || outcome === "after"
  const stop = isDisabled ? 0 : outcomes.findIndex((outcome) => !canRetry(outcome))
  const last_ = stop === -1 ? 3 : stop
  const wait = outcomes.slice(0, last_).reduce((sum, outcome, i) => sum + (outcome === "after" ? 7 : 500 * 2 ** i), 0)
  check(calls === last_ + 1, `${calls} calls`)
  check(world.now === wait, `waits ${world.now}`)
  check(fiber.pollUnsafe()?._tag === (outcomes[last_] === "ok" ? "Success" : "Failure"), "gives the last outcome")
}

type Part = "1" | "2"

const eventOf = (kind: "message" | "added" | "removed" | "stop", platform: Platform, id: Part, user: Part) => {
  const thread = ChatThread.make(platform, "x")
  switch (kind) {
    case "message":
      return { _tag: "MessageCreated", thread, message: { thread, id, author: { id: user } } }
    case "stop":
      return { _tag: "StopRequested", thread, id, userId: user }
    default:
      return {
        _tag: kind === "added" ? "ReactionAdded" : "ReactionRemoved",
        thread,
        messageId: id,
        userId: user,
        emoji: "ok"
      }
  }
}

/** Events of different kinds, messages, or users of a reaction have different keys, and so have two platforms. */
export const keysDiffer = (
  kind: "message" | "added" | "removed" | "stop",
  other: "message" | "added" | "removed" | "stop",
  id: Part,
  otherId: Part,
  user: Part,
  otherUser: Part,
  isOtherPlatform: boolean
) => {
  const keyOf = (event: unknown) => ChatEvent.dedupeKey(event as ChatEvent.ChatEvent)
  const isReaction = kind === "added" || kind === "removed"
  // The documented key of a reaction has no thread.
  if (isReaction && isOtherPlatform) return
  const isSame = kind === other && id === otherId && (!isReaction || user === otherUser) && !isOtherPlatform
  const [a, b] = [
    keyOf(eventOf(kind, "a", id, user)),
    keyOf(eventOf(other, isOtherPlatform ? "b" : "a", otherId, otherUser))
  ]
  check((a === b) === isSame, `${a} and ${b}`)
}

/** Text that measures over the limit is refused before a call, and no other. */
export const measures = (text: "" | "abc" | "abcd", limit: 0 | 3 | 4) => {
  const world = new World()
  const exit = world.syncExit(ChatAdapter.checkMessageLength(adapterOf("a", "1", limit).descriptor, "post", text))
  check(Exit.isSuccess(exit) === text.length <= limit, `${text.length} of ${limit}`)
}

/** What a layer registers is there for the router above it. */
export const layersRegister = (platform: Platform, isLeftOut: boolean) => {
  const world = new World()
  const layer = isLeftOut
    ? Chat.layer
    : ChatAdapter.layer(Effect.succeed(adapterOf(platform, "1"))).pipe(Layer.provideMerge(Chat.layer))
  const names = world.sync(
    Effect.flatMap(ChatAdapter.Registry, (registry) => registry.descriptors).pipe(Effect.provide(layer))
  )
  check(names.map((descriptor) => descriptor.platform).join() === (isLeftOut ? "" : platform), "registered")
}
