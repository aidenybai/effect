// @mutant chat/ChatInteraction.ts :: if (wire.raw) return encoded as string => if (typeof encoded === "string") return encoded
// @mutant chat/ChatInteraction.ts :: if (!field.optional) return Option.none() => void field.optional
// @mutant chat/ChatInteraction.ts :: if (entry === undefined || !matches(entry.definition, event)) { => if (entry === undefined) {
// @mutant chat/ChatInteraction.ts :: if (entries.has(id) || ids.has(id)) { => if (ids.has(id)) {
import * as ChatInteraction from "effect/chat/ChatInteraction"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Layer from "effect/Layer"
import * as Logger from "effect/Logger"
import * as Option from "effect/Option"
import * as Schema from "effect/Schema"
import { check, World } from "../../src/World.ts"
import { thread } from "./chatSupport.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

type Text = "" | "a" | "1" | "null" | "\"" | "{}"

/** A value comes back from the string that a button carries, also a text that looks like JSON. */
export const valuesRoundTrip = (text: Text, count: 0 | 1 | -1, isFlag: boolean) => {
  const cases: ReadonlyArray<readonly [Schema.Codec<any, any>, unknown]> = [
    [Schema.String, text],
    [Schema.Union([Schema.String, Schema.Int]), text],
    [Schema.Union([Schema.String, Schema.Int]), count],
    [Schema.Struct({ text: Schema.String, isFlag: Schema.Boolean }), { text, isFlag }],
    [Schema.Array(Schema.NullOr(Schema.String)), [text, null]]
  ]
  for (const [index, [schema, value]] of cases.entries()) {
    const back = ChatInteraction.decodeValue(schema, ChatInteraction.encodeValue(schema, value))
    check(Option.isSome(back) && JSON.stringify(back.value) === JSON.stringify(value), `${index}: ${text} ${count}`)
  }
}

const deploy = ChatInteraction.button("deploy", { label: "Deploy", value: Schema.Int })
const form = ChatInteraction.modal("form", {
  title: "Form",
  metadata: Schema.Int,
  fields: {
    reason: ChatInteraction.textInput({ label: "Reason" }),
    note: ChatInteraction.textInput({ label: "Note", optional: true })
  }
})

const base = { thread, messageId: "m", userId: "u", raw: undefined }

/**
 * A handler gets only values of its own type. Anything else is reported once, and answered as if it was handled: a
 * submit closes its modal and a click is acknowledged.
 */
export const routes = (
  id: "deploy" | "form" | "other",
  isSubmit: boolean,
  value: "1" | "x" | "none",
  reason: "text" | "none",
  hasNote: boolean
) => {
  const world = new World()
  let got: ReadonlyArray<string> = []
  let why: ReadonlyArray<string> = []
  const layer = ChatInteraction.group(deploy, form).toLayer({
    deploy: (click) =>
      Effect.sync(() => {
        got = [...got, `deploy ${click.value}`]
        return ChatInteraction.ack
      }),
    form: (submit) =>
      Effect.sync(() => {
        got = [...got, `form ${submit.metadata} ${submit.values.reason} ${submit.values.note}`]
        return ChatInteraction.close
      })
  }).pipe(Layer.provideMerge(ChatInteraction.layer({
    unhandled: (_, { reason }) =>
      Effect.sync(() => {
        why = [...why, reason]
      })
  })))
  const values = { ...(reason === "none" ? {} : { reason }), ...(hasNote ? { note: "n" } : {}) }
  const reply = world.sync(
    Effect.gen(function*() {
      const handler = yield* ChatInteraction.Handler
      return isSubmit
        ? yield* handler.submit(
          {
            ...base,
            _tag: "ModalSubmitted",
            id,
            values,
            ...(value === "none" ? {} : { metadata: value })
          } as never as ChatInteraction.ModalSubmitted
        )
        : yield* handler.click(
          {
            ...base,
            _tag: "ButtonClicked",
            id,
            ...(value === "none" ? {} : { value })
          } as never as ChatInteraction.ButtonClicked
        )
    }).pipe(Effect.provide(layer), Effect.provideService(Logger.CurrentLoggers, new Set()))
  )
  const isKnown = id === (isSubmit ? "form" : "deploy")
  const isValid = value === "1" && (!isSubmit || reason !== "none")
  const expected = !isKnown || !isValid
    ? []
    : [isSubmit ? `form 1 text ${hasNote ? "n" : undefined}` : "deploy 1"]
  check(got.join() === expected.join(), `${got.join()} instead of ${expected.join()}`)
  check(why.join() === (isKnown ? isValid ? "" : "InvalidValue" : "UnknownId"), why.join())
  check(reply._tag === (isSubmit ? "Close" : "Ack"), reply._tag)
}

/** An id belongs to one definition, in one group or in two. */
export const registersOnce = (isSameGroup: boolean, isSameId: boolean) => {
  const world = new World()
  const other = ChatInteraction.button(isSameId ? "deploy" : "undo", { label: "Undo" })
  const handlers = {
    deploy: () => Effect.succeed(ChatInteraction.ack),
    undo: () => Effect.succeed(ChatInteraction.ack)
  }
  const groups = isSameGroup
    ? ChatInteraction.group(deploy, other).toLayer(handlers as never)
    : Layer.mergeAll(
      ChatInteraction.group(deploy).toLayer(handlers as never),
      ChatInteraction.group(other).toLayer(handlers as never)
    )
  const fiber = world.fork(Effect.void.pipe(Effect.provide(groups.pipe(Layer.provideMerge(ChatInteraction.layer())))))
  while (world.runTask(0) || world.runTimer()) {
    // Runs until nothing is left.
  }
  const exit = fiber.pollUnsafe()
  check(exit !== undefined && Exit.isSuccess(exit as Exit.Exit<unknown>) !== isSameId, "a second definition")
}
