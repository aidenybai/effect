// @mutant internal/core.ts :: Equal.equals(previous, reason) => previous === reason
// @mutant internal/core.ts :: self.concat(that) => that.concat(self)
// @mutant internal/effect.ts :: if (reason._tag === "Die") die ??= reason => if (reason._tag === "Die") die = reason
// @mutant internal/effect.ts :: return failures.length === 0 ? exitVoid : => return failures.length < 2 ? exitVoid :
import * as Cause from "effect/Cause"
import * as Exit from "effect/Exit"

type Tag = "Fail" | "Die" | "Interrupt"
type Reason = { readonly tag: Tag; readonly value: number }
type Causes = ReadonlyArray<Reason>
type Exits = { readonly tag: "Success"; readonly value: number } | { readonly tag: "Failure"; readonly cause: Causes }

const values = [1, 2]
const tags: ReadonlyArray<Tag> = ["Fail", "Die", "Interrupt"]
const reasons = tags.flatMap((tag) => values.map((value): Reason => ({ tag, value })))
const tiny: ReadonlyArray<Causes> = [[], ...reasons.map((reason) => [reason])]
const causes: ReadonlyArray<Causes> = [...tiny, ...reasons.flatMap((a) => reasons.map((b) => [a, b]))]
const exitsOf = (causes: ReadonlyArray<Causes>): ReadonlyArray<Exits> => [
  ...values.map((value) => ({ tag: "Success" as const, value })),
  ...causes.map((cause) => ({ tag: "Failure" as const, cause }))
]
const functions = values.flatMap((a) => values.map((b) => [a, b]))

const calls: ReadonlyArray<any> = [
  { op: "none" },
  ...causes.flatMap((self) => [
    ...causes.map((that) => ({ op: "combine", self, that })),
    ...functions.map((f) => ({ op: "map", self, f })),
    { op: "squash", self },
    { op: "interruptors", self }
  ]),
  ...exitsOf(causes).flatMap((exit) => [
    ...functions.map((f) => ({ op: "mapExit", exit, f })),
    ...functions.map((f) => ({ op: "mapError", exit, f })),
    { op: "mapBoth", exit, f: [2, 1], g: [1, 1] }
  ]),
  ...exitsOf(tiny).flatMap((exit) => [
    ...exitsOf(tiny).map((next) => ({ op: "asVoidAll", exits: [exit, next] })),
    { op: "asVoidAll", exits: [exit] }
  ]),
  { op: "asVoidAll", exits: [] }
]

const make = { Fail: Cause.makeFailReason, Die: Cause.makeDieReason, Interrupt: Cause.makeInterruptReason }
const toCause = (cause: Causes): Cause.Cause<number> =>
  Cause.fromReasons(cause.map(({ tag, value }): Cause.Reason<number> => make[tag](value)))
const toExit = (exit: Exits): Exit.Exit<number | void, number> =>
  exit.tag === "Success" ? Exit.succeed(exit.value) : Exit.failCause(toCause(exit.cause))

const showReason = (reason: Cause.Reason<number>) => ({
  tag: reason._tag,
  value: reason._tag === "Fail" ? reason.error : reason._tag === "Die" ? reason.defect : reason.fiberId
})
const showCause = (cause: Cause.Cause<number>) => cause.reasons.map(showReason)
const showExit = (exit: Exit.Exit<number | void, number>) =>
  Exit.isSuccess(exit)
    ? { tag: "Success", value: exit.value ?? 1 }
    : { tag: "Failure", cause: showCause(exit.cause) }

/** Errors are odd and defects are even here, to see which one was thrown. */
const showSquash = (self: Causes) => {
  const squashed = Cause.squash(
    Cause.fromReasons(
      toCause(self).reasons.map((reason): Cause.Reason<unknown> =>
        Cause.isFailReason(reason) ? Cause.makeFailReason(reason) : Cause.isDieReason(reason)
          ? Cause.makeDieReason(reason)
          : reason
      )
    )
  )
  if (Cause.isReason(squashed)) return showReason(squashed as Cause.Reason<number>)
  return { tag: (squashed as Error).message === "Empty cause" ? "Empty" : "AllInterrupted" }
}

const run = ({ op, self, that, f, g, exit, exits }: any): unknown => {
  const at = (table: ReadonlyArray<number>) => (value: number | void) => table[value! - 1]
  switch (op) {
    case "none":
      return { cause: showCause(Cause.empty) }
    case "combine":
      return { cause: showCause(Cause.combine(toCause(self), toCause(that))) }
    case "map":
      return { cause: showCause(Cause.map(toCause(self), at(f))) }
    case "squash":
      return { squashed: showSquash(self) }
    case "interruptors":
      return { interruptors: Cause.interruptors(toCause(self)) }
    case "mapExit":
      return { exit: showExit(Exit.map(toExit(exit), at(f))) }
    case "mapError":
      return { exit: showExit(Exit.mapError(toExit(exit), at(f))) }
    case "mapBoth":
      return { exit: showExit(Exit.mapBoth(toExit(exit), { onFailure: at(f), onSuccess: at(g) })) }
    case "asVoidAll":
      return { exit: showExit(Exit.asVoidAll(exits.map(toExit) as Array<ReturnType<typeof toExit>>)) }
  }
}

let count = 0

export const next = () => {
  if (count < calls.length - 1) count++
}

/** @refines ./Causes.tla */
export const refinesCauses = () => ({ call: calls[count], answer: run(calls[count]) })
