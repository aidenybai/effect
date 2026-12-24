/**
 * Codes for the reasons of a cause: 0 is no reason, 1 and 2 are `Done` with that
 * value, 3 is a failure, 4 a defect and 5 an interruption.
 */
import * as Cause from "effect/Cause"

export type Code = 0 | 1 | 2 | 3 | 4 | 5

export const isDone = (code: Code): code is 1 | 2 => code === 1 || code === 2

export const isReal = (code: Code) => code === 3 || code === 4

export const makeCause = (codes: ReadonlyArray<Code>): Cause.Cause<string | Cause.Done<number>> =>
  Cause.fromReasons<string | Cause.Done<number>>(
    codes.filter((code) => code !== 0).map((code) =>
      isDone(code)
        ? Cause.makeFailReason(Cause.Done<number>(code))
        : code === 3
        ? Cause.makeFailReason("failed")
        : code === 4
        ? Cause.makeDieReason("died")
        : Cause.makeInterruptReason(1)
    )
  )
