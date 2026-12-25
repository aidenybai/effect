// @mutant chat/ChatTest.ts :: if (fault.remaining <= 0) queue!.shift() => queue!.shift()
// @mutant chat/ChatTest.ts :: return fault.landed ? => return !fault.landed ?
// @mutant chat/ChatTest.ts :: if (failOptions?.times === 0) return => void 0
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Chat from "effect/chat/Chat"
import * as ChatError from "effect/chat/ChatError"
import * as ChatTest from "effect/chat/ChatTest"
import * as Effect from "effect/Effect"
import { check, World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const layer = ChatTest.layer()

/**
 * The next `times` posts fail and no other. They are stored only if they landed. A failure that can be retried is, so
 * each attempt is a call of its own, and the post that is retried goes through.
 */
export const injects = (times: 0 | 1 | 2, isRetried: boolean, landed: boolean) => {
  const world = new World()
  const reason = isRetried ? new ChatError.RateLimited({}) : new ChatError.NotFound({})
  const fiber = world.fork(
    Effect.gen(function*() {
      const chat = yield* Chat.Chat
      const test = yield* ChatTest.ChatTest
      const thread = yield* test.makeThread()
      yield* test.failNext("edit", reason)
      yield* test.failNext("post", reason, { times, landed })
      const posts: Array<string> = []
      for (const markdown of ["a", "b", "c"]) {
        posts.push((yield* Effect.exit(chat.post(thread, { markdown })))._tag)
      }
      const messages = (yield* test.messages(thread)).map((message) => message.text)
      const calls = (yield* test.calls).map((call) => `${call.markdown} ${call.outcome}`)
      return { posts, messages, calls }
    }).pipe(Effect.provide(layer))
  )
  while (world.runTask(0) || world.runTimer()) {
    // Runs until nothing is left.
  }
  const exit = fiber.pollUnsafe()
  if (exit?._tag !== "Success") return check(false, "it fails or hangs")
  const { calls, messages, posts } = exit.value
  // What each attempt posts, in order.
  const attempts = isRetried ? [...Array.from({ length: times }, () => "a"), "a", "b", "c"] : ["a", "b", "c"]
  const outcome = (index: number) => index < times ? reason._tag : "ok"
  check(calls.join() === attempts.map((text, index) => `${text} ${outcome(index)}`).join(), calls.join())
  check(messages.join() === attempts.filter((_, index) => landed || index >= times).join(), messages.join())
  check(posts.every((tag, index) => (tag === "Success") === (isRetried || index >= times)), posts.join())
}
