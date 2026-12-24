// @mutant internal/executionPlan.ts :: times: step.attempts ? step.attempts - 1 : undefined => times: step.attempts
// @mutant internal/executionPlan.ts :: if (meta.stepIndex !== lastStepIndex) { => if (lastStepIndex === -1) {
// @mutant Stream.ts :: if (preventFallbackOnPartialStream && receivedElements) { => if (preventFallbackOnPartialStream && i > 2) {
// Effect.withExecutionPlan and Stream.withExecutionPlan with three steps of two attempts, where every
// attempt emits, fails, succeeds, dies or is interrupted. A fallback asks its `while` and its schedule
// about the error of the step before it, and is skipped when they say no, so only the first step has one.
import * as Cause from "effect/Cause"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as ExecutionPlan from "effect/ExecutionPlan"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

type Kind = "effect" | "stream" | "strict"
type Outcome = "failed" | "fatal" | "succeeded" | "died" | "interrupted"

const Step = Context.Reference<number>("Step", { defaultValue: () => 0 })

const world = new World()
let kind: Kind | "none" = "none"
let step = 0
let attempt = 0
let got = false
let out: Array<number> = []
let log: Array<readonly [number, number, Outcome]> = []
let number = 0
let isConsistent = true
let answer: ((effect: Effect.Effect<any, any>) => void) | undefined
let fiber: Fiber.Fiber<unknown, unknown> | undefined

const settle = () => {
  while (world.runBatch());
}

const outcomeOf = (cause: Cause.Cause<unknown>): Outcome =>
  Cause.hasInterrupts(cause)
    ? "interrupted"
    : Cause.hasDies(cause)
    ? "died"
    : Exit.isFailure(Exit.failCause(cause)) && (cause.reasons[0] as any).error === "fatal"
    ? "fatal"
    : "failed"

const onEvent = (event: ExecutionPlan.Event<unknown>) =>
  Effect.sync(() => {
    if (event._tag === "AttemptStart") {
      if (event.stepIndex + 1 !== step) got = false
      step = event.stepIndex + 1
      attempt = event.stepAttempt
      number = event.attempt
      return
    }
    log = [...log, [
      event.stepIndex + 1,
      event.stepAttempt,
      event._tag === "AttemptSuccess" ? "succeeded" : outcomeOf(event.cause)
    ]]
    if (event.attempt !== log.length) isConsistent = false
  })

/** Checks what an attempt is provided with. */
const seesItsStep = Effect.gen(function*() {
  const provided = yield* Step
  const meta = yield* ExecutionPlan.CurrentMetadata
  if (provided !== step || meta.stepIndex !== step - 1 || meta.attempt !== number || number !== log.length + 1) {
    isConsistent = false
  }
})

const wait = Effect.callback<any, any>((resume) => {
  answer = resume
})

const body = Effect.andThen(seesItsStep, wait)

const stream = Stream.fromPull<number, string, never, never, never>(Effect.as(seesItsStep, wait))

const plan = ExecutionPlan.make(
  { provide: Context.make(Step, 1), attempts: 2, while: (error: unknown) => error !== "fatal" },
  { provide: Context.make(Step, 2), attempts: 2 },
  { provide: Context.make(Step, 3), attempts: 2 }
)

export const start = (which: Kind) => {
  if (fiber !== undefined) return
  kind = which
  fiber = world.fork<unknown, unknown>(
    which === "effect"
      ? Effect.withExecutionPlan(body, plan, { onEvent })
      : Stream.runForEach(
        Stream.withExecutionPlan(stream, plan, { onEvent, preventFallbackOnPartialStream: which === "strict" }),
        (element) =>
          Effect.sync(() => {
            out = [...out, element]
            got = true
          })
      )
  )
  settle()
}

const reply = (effect: Effect.Effect<any, any>) => {
  const resume = answer
  if (resume === undefined) return
  answer = undefined
  resume(effect)
  settle()
}

export const fail = (error: "boom" | "fatal") => {
  if (error === "fatal" && step !== 1) return
  reply(Effect.fail(error))
}

export const succeed = () => reply(kind === "effect" ? Effect.succeed("ok") : Cause.done())

export const die = () => reply(Effect.die("defect"))

export const emit = () => {
  if (kind === "effect" || out.length === 2) return
  reply(Effect.succeed([number]))
}

export const interrupt = () => {
  if (fiber === undefined || answer === undefined) return
  answer = undefined
  fiber.interruptUnsafe()
  settle()
}

const phase = () => {
  if (fiber === undefined) return "idle"
  const exit = fiber.pollUnsafe()
  if (exit === undefined) return "running"
  if (Exit.isSuccess(exit)) return "succeeded"
  const outcome = outcomeOf(exit.cause)
  return outcome === "fatal" ? "failed" : outcome
}

export const providesTheStep = () => isConsistent

export const waitsOnlyForAnAttempt = () => (phase() === "running") === (answer !== undefined)

/** @refines ./Plan.tla */
export const refinesPlan = () => ({ kind, phase: phase(), step, try: attempt, got, out, log })
