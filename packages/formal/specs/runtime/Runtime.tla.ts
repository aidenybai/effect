// @mutant Runtime.ts :: if (annotated === undefined) return onExit(130) => if (annotated === undefined) continue
// @mutant Runtime.ts :: code = Math.max(code, annotated) => code = annotated
import * as Cause from "effect/Cause"
import * as Context from "effect/Context"
import * as Exit from "effect/Exit"
import * as Runtime from "effect/Runtime"
import { check } from "../../src/World.ts"

/** An exit code, -1 for none, or -2 for one that isn't a number. */
type Code = -2 | -1 | 0 | 3 | 7

const getCode = (exit: Exit.Exit<unknown, unknown>) => {
  let codes: ReadonlyArray<number> = []
  Runtime.defaultTeardown(exit, (code) => {
    codes = [...codes, code]
  })
  check(codes.length === 1, "the teardown reports one code")
  return codes[0]
}

const makeError = (code: Code) => ({
  _tag: "Problem",
  ...(code === -1 ? {} : { [Runtime.errorExitCode]: code === -2 ? "7" : code })
})

const interruptReason = (code: Code): Cause.Reason<never> => {
  const reason = Cause.interrupt(1).reasons[0]
  if (code < 0) return reason
  return Cause.annotate(Cause.fromReasons([reason]), Context.make(Runtime.InterruptExitCode, code)).reasons[0]
}

export const exitsWithZero = (value: 0 | 5) => {
  check(getCode(Exit.succeed(value)) === 0, "a success exits with 0")
}

/** A failure or a defect exits with its own code, and with 1 if it has none. */
export const exitsWithCode = (code: Code, isDefect: boolean) => {
  const error = makeError(code)
  const exit = isDefect ? Exit.die(error) : Exit.fail(error)
  check(getCode(exit) === (code < 0 ? 1 : code), "the error decides the code")
}

/** Interrupts exit with 130, unless each one has a code: then the highest one counts. */
export const exitsAfterInterrupts = (first: Code, second: Code) => {
  const exit = Exit.failCause(Cause.fromReasons([interruptReason(first), interruptReason(second)]))
  const expected = first < 0 || second < 0 ? 130 : Math.max(first, second)
  check(getCode(exit) === expected, "the interrupts decide the code")
}

/** An error beside an interrupt decides the code. */
export const prefersErrors = (code: Code, isFirst: boolean) => {
  const error = Cause.fail(makeError(code)).reasons[0]
  const reasons = isFirst ? [error, interruptReason(7)] : [interruptReason(7), error]
  const exit = Exit.failCause(Cause.fromReasons(reasons))
  check(getCode(exit) === (code < 0 ? 1 : code), "the error decides the code")
}
