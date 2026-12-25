// A consumer of a pull, or of a take that becomes one, gets exactly one outcome.
// @mutant Pull.ts :: !Result.isFailure(halt) ? options.onDone => Result.isFailure(halt) ? options.onDone
// @mutant Take.ts :: Exit.isSuccess(take) ? Cause.done(take.value) => Exit.isSuccess(take) ? Cause.done(undefined as any)
// @mutant Pull.ts :: catchCauseFilter(effect, filterDoneLeftover as any, => catchCauseFilter(effect, filterNoDone as any,
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Pull from "effect/Pull"
import * as Take from "effect/Take"
import { World } from "../../src/World.ts"
import { type Code, isDone, isReal, makeCause } from "./Causes.ts"

type Handled = readonly [branch: "value" | "end" | "failure", what: number | string]

const world = new World()
let handled: ReadonlyArray<Handled> = []
let expected: Handled | undefined = undefined
let hasRun = false

const describe = (cause: Cause.Cause<unknown>): string =>
  cause.reasons.map((reason) => reason._tag === "Fail" && Cause.isDone(reason.error) ? "Done" : reason._tag).join()

const handle = (branch: Handled[0]) => (what: number | string) =>
  Effect.sync(() => {
    handled = [...handled, [branch, what]]
  })

const outcomeOf = (codes: ReadonlyArray<Code>): Handled => {
  const end = codes.find(isDone)
  return end !== undefined && !codes.some(isReal)
    ? ["end", end]
    : ["failure", describe(makeCause(codes.filter((code) => !isDone(code))))]
}

/** Each case runs once, because every fiber is a new state. */
const consume = (outcome: Handled, consumer: Effect.Effect<unknown, unknown>) => {
  if (hasRun) return
  hasRun = true
  expected = outcome
  world.syncExit(consumer)
}

const match = <E>(pull: Pull.Pull<number, E, number>) =>
  Pull.matchEffect(pull, {
    onSuccess: handle("value"),
    onDone: handle("end"),
    onFailure: (cause) => handle("failure")(describe(cause))
  })

export const matchValue = () => consume(["value", 7], match(Effect.succeed(7)))

export const matchCause = (first: Code, second: Code, third: Code) => {
  const codes = [first, second, third]
  consume(outcomeOf(codes), match(Effect.failCause(makeCause(codes)) as Pull.Pull<number, string, number>))
}

export const catchDone = (first: Code, second: Code) => {
  const pull = Effect.failCause(makeCause([first, second])) as Pull.Pull<number, string, number>
  consume(
    outcomeOf([first, second]),
    Effect.matchCauseEffect(Pull.catchDone(pull, handle("end")), {
      onSuccess: () => Effect.void,
      onFailure: (cause) => handle("failure")(describe(cause))
    })
  )
}

const matchTake = (take: Take.Take<number, string, number>) => match(Effect.map(Take.toPull(take), (batch) => batch[0]))

export const takeBatch = () => consume(["value", 7], matchTake([7]))

export const takeEnd = () => consume(["end", 2], matchTake(Exit.succeed(2)))

export const takeFailure = (first: 3 | 4 | 5, second: 0 | 3 | 4 | 5) => {
  const cause = makeCause([first, second]) as Cause.Cause<string>
  consume(["failure", describe(cause)], matchTake(Exit.failCause(cause)))
}

export const getsExactlyOneOutcome = () =>
  !hasRun || handled.length === 1 && expected !== undefined &&
    handled[0][0] === expected[0] && handled[0][1] === expected[1]
