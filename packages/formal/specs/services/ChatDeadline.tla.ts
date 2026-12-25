// @mutant chat/ChatInteraction.ts :: ? handler.refused(event, lateClick(event)) => ? Effect.void
// @mutant chat/ChatInteraction.ts :: restore(Effect.timeoutOption(Fiber.await(fiber), deadline)) => Effect.timeoutOption(Fiber.await(fiber), deadline)
// @mutant chat/ChatInteraction.ts :: yield* Effect.forkDetach(Fiber.interrupt(fiber)) => yield* Effect.void
import * as ChatInteraction from "effect/chat/ChatInteraction"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"
import { thread } from "./chatSupport.ts"

const world = new World()

let kind: "none" | "click" | "submit" = "none"
let state: "running" | "ack" | "modal" | "stopped" = "running"
let isCut = false
let hasBegun = false
let refusals = 0
let resumeHandler: ((effect: Effect.Effect<never>) => void) | undefined
let fiber: Fiber.Fiber<{ readonly _tag: string }> | undefined

const answer = Effect.callback<never>((resume) => {
  hasBegun = true
  resumeHandler = resume
  return Effect.sync(() => {
    resumeHandler = undefined
    state = "stopped"
  })
})

const handler = ChatInteraction.Handler.of({
  click: () => answer,
  submit: () => answer,
  command: () => answer,
  refused: () =>
    Effect.sync(() => {
      refusals++
    })
})

const base = { id: "i", thread, messageId: "m", userId: "u", raw: undefined }
const modal = { _tag: "Modal", id: "m", title: "t", elements: [] }

/** The adapter gets a click or a submit. */
export const begin = (event: "click" | "submit") => {
  if (fiber !== undefined) return
  kind = event
  const deadline = Duration.seconds(2)
  const handled: Effect.Effect<{ readonly _tag: string }, never, ChatInteraction.Handler> = event === "click"
    ? ChatInteraction.handle({ ...base, _tag: "ButtonClicked" } as never as ChatInteraction.ButtonClicked, deadline)
    : ChatInteraction.handle(
      { ...base, _tag: "ModalSubmitted", values: {} } as never as ChatInteraction.ModalSubmitted,
      deadline
    )
  fiber = world.fork(Effect.provideService(handled, ChatInteraction.Handler, handler))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** The deadline is long after the handler began. @fair */
export const expire = () => {
  if (hasBegun) world.runTimer()
}

export const reply = (value: "ack" | "modal") => {
  if (resumeHandler === undefined) return
  const resume = resumeHandler
  resumeHandler = undefined
  state = value
  const result = Effect.succeed(value === "ack" ? { _tag: "Ack" } : { _tag: "OpenModal", modal }) as Effect.Effect<
    never
  >
  resume(result)
}

export const interrupt = () => {
  if (fiber === undefined || isCut || fiber.pollUnsafe() !== undefined) return
  isCut = true
  fiber.interruptUnsafe()
  if (!hasBegun) state = "stopped"
}

const caller = () => {
  const exit = fiber?.pollUnsafe()
  if (exit === undefined) return "waiting"
  if (Exit.isFailure(exit)) return "gone"
  return exit.value._tag === "Late" ? "late" : "answered"
}

/** The caller gets what the handler replied. */
export const givesTheReply = () => {
  const exit = fiber?.pollUnsafe()
  if (exit === undefined || Exit.isFailure(exit) || exit.value._tag === "Late") return true
  return exit.value._tag === (state === "modal" ? "OpenModal" : "Ack")
}

export const refusesOnce = () => refusals <= 1

const isAnswered = () => fiber?.pollUnsafe() !== undefined

/** @leadsTo isAnswered */
export const isWaiting = () => fiber !== undefined && !isAnswered()

/** @leadsTo tellsTheHandler */
export const isLateModal = () => kind === "click" && caller() === "late" && state === "modal" && !tellsTheHandler()
const tellsTheHandler = () => refusals === 1

/** @leadsTo stopsTheHandler */
export const isLateSubmit = () => kind === "submit" && caller() === "late" && !stopsTheHandler()
const stopsTheHandler = () => state !== "running"

/** @refines ./ChatDeadline.tla */
export const spec = () => ({ kind, handler: state, caller: caller(), cut: isCut, refused: refusals > 0 })
