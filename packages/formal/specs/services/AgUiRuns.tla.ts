// @mutant ai/AgUi.ts :: const events = Array.from(open.values()).reverse() => const events = Array.from(open.values())
// @mutant ai/AgUi.ts :: return [...closeOpen(), event] => return [event]
// @mutant ai/AgUi.ts :: if (streamedToolCalls.has(part.id)) return noEvents => void streamedToolCalls
// @mutant ai/AgUi.ts :: if (part.preliminary) return noEvents => void part.preliminary
// @mutant ai/Skill.ts :: const instructions = markdown.slice(match[0].length).replace(/^\r?\n/, "") => const instructions = markdown.slice(match[0].length).trimStart()
import * as AgUi from "effect/ai/AgUi"
import type * as AgUiSchema from "effect/ai/AgUiSchema"
import * as IdGenerator from "effect/ai/IdGenerator"
import type * as Response from "effect/ai/Response"
import * as Skill from "effect/ai/Skill"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Logger from "effect/Logger"
import * as Stream from "effect/Stream"
import { check, World } from "../../src/World.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const collect = <A, E>(stream: Stream.Stream<A, E>): Exit.Exit<ReadonlyArray<A>, E> => {
  const world = new World()
  // The errors are logged with the local time, which tla-ts can't tell.
  const fiber = world.fork(Effect.provideService(Stream.runCollect(stream), Logger.CurrentLoggers, new Set()))
  while (world.runTask(0) || world.runTimer()) {
    // Runs until nothing is left.
  }
  return fiber.pollUnsafe() ?? Exit.die("it hangs")
}

type Step = "none" | "text" | "end text" | "tool" | "end tool" | "step" | "end step" | "finish" | "error" | "start"

const eventOf = (step: Step): AgUiSchema.Event | undefined => {
  switch (step) {
    case "none":
      return undefined
    case "text":
      return { type: "TEXT_MESSAGE_START", messageId: "m", role: "assistant" }
    case "end text":
      return { type: "TEXT_MESSAGE_END", messageId: "m" }
    case "tool":
      return { type: "TOOL_CALL_START", toolCallId: "t", toolCallName: "n" }
    case "end tool":
      return { type: "TOOL_CALL_END", toolCallId: "t" }
    case "step":
      return { type: "STEP_STARTED", stepName: "s" }
    case "end step":
      return { type: "STEP_FINISHED", stepName: "s" }
    case "finish":
      return { type: "RUN_FINISHED", threadId: "x", runId: "y" }
    case "error":
      return { type: "RUN_ERROR", message: "e" }
    case "start":
      return { type: "RUN_STARTED", threadId: "other", runId: "other" }
  }
}

const closers: Record<string, string> = {
  TEXT_MESSAGE_START: "TEXT_MESSAGE_END",
  TOOL_CALL_START: "TOOL_CALL_END",
  STEP_STARTED: "STEP_FINISHED"
}

/**
 * A run starts once and ends once, with nothing after it. One that finishes has closed all that it opened, the last
 * one first, and keeps the events that it was given in their order.
 */
export const wellFormed = (
  first: Step,
  second: Step,
  third: "none" | "end text" | "end step" | "finish",
  isFailing: boolean
) => {
  const given = [first, second, third].flatMap((step) => eventOf(step) ?? [])
  const source: Stream.Stream<AgUiSchema.Event, string> = isFailing
    ? Stream.concat(Stream.fromIterable(given), Stream.fail("secret"))
    : Stream.fromIterable(given)
  const exit = collect(AgUi.withRunLifecycle({ threadId: "thread", runId: "run" })(source))
  if (!Exit.isSuccess(exit)) return check(false, "never fails")
  const events = exit.value
  const types = events.map((event) => event.type as string)
  const shown = types.join()
  check(types[0] === "RUN_STARTED" && types.lastIndexOf("RUN_STARTED") === 0, `starts once ${shown}`)
  const ends = types.filter((type) => type === "RUN_FINISHED" || type === "RUN_ERROR")
  check(ends.length === 1 && types[types.length - 1] === ends[0], `ends once ${shown}`)
  check(!JSON.stringify(events).includes("secret"), "doesn't tell the client what failed")
  const stop = given.findIndex((event) => event.type === "RUN_FINISHED" || event.type === "RUN_ERROR")
  const kept = (stop === -1 ? given : given.slice(0, stop)).filter((event) => event.type !== "RUN_STARTED")
  check(kept.every((event, index) => events[index + 1] === event), `keeps the events ${shown}`)
  const wasFailing = isFailing && stop === -1
  check((ends[0] === "RUN_ERROR") === (wasFailing || (stop !== -1 && given[stop].type === "RUN_ERROR")), shown)
  if (ends[0] === "RUN_ERROR") return
  // The same thing opened twice is one thing, whose place is the first.
  let open: ReadonlyArray<string> = []
  for (const event of kept) {
    const closer = closers[event.type]
    if (closer === undefined) open = open.filter((type) => type !== event.type)
    else if (!open.includes(closer)) open = [...open, closer]
  }
  check(types.slice(1 + kept.length, -1).join() === [...open].reverse().join(), `closes what is open ${shown}`)
}

type Part = "none" | "text" | "stream tool" | "tool" | "result" | "early result" | "finish"

const partsOf = (part: Part, index: number): ReadonlyArray<object> => {
  const call = { type: "tool-call", id: "t", name: "n", params: { a: 1 } }
  const result = { type: "tool-result", id: "t", name: "n", isFailure: false, encodedResult: 1, preliminary: false }
  switch (part) {
    case "none":
      return []
    case "text":
      return [
        { type: "text-start", id: `m${index}` },
        { type: "text-delta", id: `m${index}`, delta: "a" },
        { type: "text-end", id: `m${index}` }
      ]
    case "stream tool":
      return [
        { type: "tool-params-start", id: "t", name: "n" },
        { type: "tool-params-delta", id: "t", delta: "{\"a\":1}" },
        { type: "tool-params-end", id: "t" },
        call
      ]
    case "tool":
      return [call]
    case "result":
      return [result]
    case "early result":
      return [{ ...result, preliminary: true }]
    case "finish":
      return [{ type: "finish", reason: "stop" }]
  }
}

/** Each step is numbered and closed, and a tool call says its name and arguments once, streamed or not. */
export const convertsParts = (first: Part, second: Part, third: Part) => {
  const steps = [first, second, third]
  const parts = steps.flatMap(partsOf) as unknown as ReadonlyArray<Response.AnyPart>
  const exit = collect(
    AgUi.fromStreamParts(Stream.fromIterable(parts)).pipe(
      Stream.provideService(IdGenerator.IdGenerator, { generateId: () => Effect.succeed("id") }),
      AgUi.withRunLifecycle({ threadId: "thread", runId: "run" })
    )
  )
  if (!Exit.isSuccess(exit)) return check(false, "never fails")
  const events = exit.value
  const shown = steps.join()
  const count = (type: string) => events.filter((event) => event.type === type).length
  const calls = steps.filter((step) => step === "tool").length + steps.filter((step) => step === "stream tool").length
  // A call that was streamed isn't told again when it comes as a whole.
  const again = steps.reduce(
    (sum, step, index) => sum + (step === "tool" && steps.slice(0, index).includes("stream tool") ? 1 : 0),
    0
  )
  check(count("TOOL_CALL_START") === calls - again && count("TOOL_CALL_ARGS") === calls - again, `${shown}: calls`)
  check(count("TOOL_CALL_RESULT") === steps.filter((step) => step === "result").length, `${shown}: results`)
  const names = events.flatMap((event) => event.type === "STEP_STARTED" ? [event.stepName] : [])
  const closed = events.flatMap((event) => event.type === "STEP_FINISHED" ? [event.stepName] : [])
  check(names.join() === closed.join() && names.every((name, index) => name === `step-${index + 1}`), `${shown}: steps`)
}

type Text = "a" | "\n" | "---\n" | "\"" | ": #" | "\\" | "\ufeff"

/** A skill comes back from its files. */
export const skillsRoundTrip = (description: Text, start: Text, end: "a" | "\n" | "---\n") => {
  const world = new World()
  const skill = Skill.make({
    frontmatter: { name: "a", description: `d${description}`, metadata: { key: description } },
    instructions: start + end,
    files: { "x.md": end }
  })
  const files = Skill.toFiles(skill)
  const exit = world.syncExit(Skill.fromFiles(files))
  check(Exit.isSuccess(exit) && JSON.stringify(exit.value) === JSON.stringify(skill), files["SKILL.md"])
}
