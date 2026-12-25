// @mutant chat/ChatMarkdown.ts :: fence === undefined ? "" : fence.line + "\n" => fence === undefined ? "" : "\n"
// @mutant chat/ChatMarkdown.ts :: if (lines[i].boundary && lines[i].end <= most) candidates.push(lines[i].end) => if (lines[i].end <= most) candidates.push(lines[i].end)
// @mutant chat/ChatMarkdown.ts :: overflowBytes = utf8Length(input.slice(end)) => overflowStart = end + 1
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as ChatMarkdown from "effect/chat/ChatMarkdown"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Option from "effect/Option"
import { check, World } from "../../src/World.ts"
import { type Content, platformOf, postedAs, thread } from "./chatSupport.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

type Piece = "" | "ab\n" | "abcd efg" | "\n" | "x\n\n" | "```\n" | "  "

const send = (markdown: string, length: number, options: ChatMarkdown.Options<never>) => {
  const world = new World()
  const messages: Array<string> = []
  const files: Array<string> = []
  const layer = platformOf({ length, capabilities: [] }, {
    post: (_, content: Content) =>
      Effect.sync(() => {
        messages.push(content.markdown)
        for (const file of content.files ?? []) files.push(new TextDecoder().decode(file.content))
        return postedAs(String(messages.length))
      })
  })
  const fiber = world.fork(ChatMarkdown.post(thread, markdown, options).pipe(Effect.provide(layer)))
  while (world.runTask(0) || world.runTimer()) {
    // Runs until nothing is left.
  }
  const exit = fiber.pollUnsafe() ?? Exit.die("it hangs")
  return { exit, files, messages }
}

const countFences = (markdown: string) => markdown.split("\n").filter((line) => /^ {0,3}```$/.test(line)).length

/** The text up to the end of its first paragraph or code. */
const firstBlock = (text: string) => {
  let block = ""
  for (const line of text.split(/(?<=\n)/)) {
    block += line
    const isOpen = countFences(block) % 2 === 1
    if (!isOpen && block.trim() !== "" && (line.trim() === "" || line.trim() === "```")) return block
  }
  return block
}

/**
 * The parts put together are the input. Each fits, shows its own text, closes the fences it opens, and ends at a
 * blank line or a closed fence if one fits. Limits under 12 are too small for a fence and its text.
 */
export const splits = (a: Piece, b: Piece, c: Piece, length: 12 | 16) => {
  const input = a + b + c
  const { exit, messages } = send(input, length, { maxParts: 50 })
  if (!Exit.isSuccess(exit)) return check(false, JSON.stringify(input))
  const parts = exit.value.parts
  const shown = JSON.stringify([input, messages])
  check(messages.every((message) => message.length <= length), `each fits ${shown}`)
  if (input.trim() === "") return check(parts.length === 0 && messages.length === 0, `posts nothing ${shown}`)
  check(parts.map((part) => part.text).join("") === input, `keeps the text ${shown}`)
  check(parts.every((part, index) => part.markdown === messages[index]), `says what it posted ${shown}`)
  check(parts.length === messages.length, `says all it posted ${shown}`)
  // A blank message goes out only before a paragraph that doesn't fit after it: services-chat-markdown-blank-message.
  check(
    parts.every((part, index) => {
      if (part.markdown.trim() !== "") return true
      const rest = parts.slice(index + 1).map((other) => other.text).join("")
      const next = part.text + firstBlock(rest)
      return next.length + (countFences(next) % 2 === 0 ? 0 : "\n```".length) > length
    }),
    `no blank one ${shown}`
  )
  check(parts.every((part) => part.markdown.includes(part.text.trim())), `shows its text ${shown}`)
  check(parts.every((part) => countFences(part.markdown) % 2 === 0), `closes its fences ${shown}`)
  // A message ends inside a paragraph only if there is no earlier end of a paragraph in it.
  if (!input.includes("`")) {
    check(
      parts.slice(0, -1).every((part) => /\n\s*\n$/.test(part.text) || !/\S[^\S\n]*\n\s*?\n/.test(part.text)),
      `ends at a paragraph ${shown}`
    )
  }
}

/** Past `maxParts`, the rest goes into one file, or the error says what is left. Nothing is lost or said twice. */
export const overflows = (a: Piece, b: Piece, maxParts: 1 | 2, isFile: boolean) => {
  const input = a + b + "abcd efgh"
  const { exit, files, messages } = send(input, 12, {
    maxParts,
    overflow: isFile ? { file: { name: "rest.md" } } : "fail"
  })
  check(messages.length <= maxParts + (isFile ? 1 : 0), `${messages.length} messages`)
  if (Exit.isSuccess(exit)) {
    const parts = exit.value.parts
    check(parts.map((part) => part.text).join("") === input, "keeps the text")
    const rest = parts.filter((part) => part.kind === "overflowFile").map((part) => part.text)
    return check(rest.length <= 1 && files.join() === rest.join(), "the file has the rest")
  }
  const error = Option.getOrThrow(Exit.findErrorOption(exit))
  check(!isFile && error.cause._tag === "Overflow" && error.uncertain === undefined, error.cause._tag)
  check(error.posted.map((part) => part.text).join("") + error.remaining === input, "splits the input")
  // Text that is sent later starts with the line that opened its fence.
  const before = input.slice(0, input.length - error.remaining.length)
  check((error.remainingFence === undefined) === (countFences(before) % 2 === 0), "knows the open fence")
}
