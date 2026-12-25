/**
 * When a tool handler dies, `LanguageModel.streamText` fails with that defect. If the answer was then cut off (its
 * finish has the reason "length"), the stream ends well instead: the defect is dropped, and the call gets a failure
 * that says its handler "was interrupted", though it had crashed before. A comment in the source says that handlers
 * "that are still running" are interrupted then, and nothing of those that had already failed, so this may be meant.
 *
 * Prints how the stream ends for both reasons. Both should show the defect.
 */
import * as IdGenerator from "effect/ai/IdGenerator"
import * as LanguageModel from "effect/ai/LanguageModel"
import type * as Response from "effect/ai/Response"
import * as Tool from "effect/ai/Tool"
import * as Toolkit from "effect/ai/Toolkit"
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Schema from "effect/Schema"
import * as Stream from "effect/Stream"

const toolkit = Toolkit.make(Tool.make("lookUp", {
  parameters: Schema.Struct({ id: Schema.String }),
  success: Schema.String
}))

const run = async (reason: "tool-calls" | "length") => {
  const usage = { inputTokens: {}, outputTokens: {} }
  const parts = [
    { type: "tool-call", id: "x", name: "lookUp", params: { id: "x" } },
    // The handler starts when the stream goes on, and has crashed long before the finish.
    { type: "text-start", id: "t" },
    { type: "finish", reason, usage }
  ] as unknown as ReadonlyArray<Response.StreamPartEncoded>
  let hasCrashed = false
  const results: Array<unknown> = []
  const exit = await Effect.runPromiseExit(
    Effect.gen(function*() {
      const model = yield* LanguageModel.make({
        generateText: () => Effect.die("not used"),
        streamText: () =>
          Stream.fromIterable(parts).pipe(
            Stream.rechunk(1),
            Stream.mapEffect((part) => Effect.delay(Effect.succeed(part), part.type === "finish" ? 100 : 0))
          )
      })
      yield* LanguageModel.streamText({ prompt: "p", toolkit }).pipe(
        Stream.runForEach((part) =>
          Effect.sync(() => {
            if (part.type === "tool-result") results.push(part.result)
          })
        ),
        Effect.provideService(LanguageModel.LanguageModel, model),
        Effect.provideService(IdGenerator.IdGenerator, { generateId: () => Effect.succeed("id") }),
        Effect.provide(toolkit.toLayer({
          lookUp: () =>
            Effect.suspend(() => {
              hasCrashed = true
              return Effect.die(new Error("a bug in the handler"))
            })
        }))
      )
    })
  )
  const end = Exit.isSuccess(exit) ? "ends well" : Cause.pretty(exit.cause).split("\n")[0]
  console.log(`${reason}:`, end, { hasCrashed, results: JSON.stringify(results) })
  return hasCrashed && Exit.isSuccess(exit)
}

const complete = await run("tool-calls")
const truncated = await run("length")
process.exitCode = !complete && truncated ? 1 : 0
