// @mutant internal/core.ts :: if (overwrite || !newAnnotations.has(key)) => if (overwrite && !newAnnotations.has(key))
// @mutant internal/effect.ts :: self.reasons.length > 0 && self.reasons.every(isInterruptReason) => self.reasons.every(isInterruptReason)
import * as Cause from "effect/Cause"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Equal from "effect/Equal"
import * as Exit from "effect/Exit"
import * as Hash from "effect/Hash"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

class Name extends Context.Service<Name, string>()("Name") {}
class Size extends Context.Service<Size, number>()("Size") {}

/** Values that a truthiness test would drop, and an object. */
const makeValues = () => [undefined, null, 0, NaN, "", { a: 1 }]
/** New objects for each law, as the caches of Hash and Equal would become states of the model. */
const makeCauses = (values = makeValues()): ReadonlyArray<Cause.Cause<unknown>> => [
  Cause.empty,
  ...values.map(Cause.fail),
  ...values.map(Cause.die),
  Cause.interrupt(),
  Cause.interrupt(0),
  Cause.annotate(Cause.fail(0), Context.make(Name, "a")),
  Cause.annotate(Cause.fail(0), Context.make(Name, "b")),
  Cause.fromReasons([Cause.makeInterruptReason(0), Cause.makeDieReason(""), Cause.makeFailReason(null)])
]
type Index = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17

export const causeLaws = (i: Index, j: Index) => {
  const causes = makeCauses()
  const [a, b] = [causes[i], causes[j]]
  const both = Cause.combine(a, b)
  check(Cause.isCause(both), "combine gives a cause")
  check(Cause.combine(a, Cause.empty) === a && Cause.combine(Cause.empty, a) === a, "empty is the identity")
  check(Cause.combine(a, a) === a, "combine is idempotent, and gives self back")
  check(Cause.combine(both, b) === both || a === Cause.empty, "a cause that has the reasons already comes back")
  check(both.reasons.every((r) => [...a.reasons, ...b.reasons].includes(r)), "combine makes no new reason")
  check(Equal.equals(a, b) === (i === j), "causes are equal when their reasons and annotations are")
  check(i !== j || Hash.hash(a) === Hash.hash(Cause.fromReasons(a.reasons)), "equal causes have the same hash")
  check(
    Cause.hasInterruptsOnly(both) === (both.reasons.length > 0 && !Cause.hasFails(both) && !Cause.hasDies(both)),
    "hasInterruptsOnly"
  )
  check(Cause.hasFails(both) === Result.isSuccess(Cause.findFail(both)), "findFail finds one when hasFails")
  check(Cause.hasDies(both) === Result.isSuccess(Cause.findDie(both)), "findDie finds one when hasDies")
  check(Cause.hasDies(both) === Result.isSuccess(Cause.findDefect(both)), "and so does findDefect")
  check(Cause.hasInterrupts(both) === Result.isSuccess(Cause.findInterrupt(both)), "findInterrupt too")
  check(Cause.hasInterrupts(both) === Result.isSuccess(Cause.filterInterruptors(both)), "and filterInterruptors")
  const error = Cause.findError(both)
  const option = Cause.findErrorOption(both)
  check(Result.isSuccess(error) === Option.isSome(option), "findErrorOption agrees with findError")
  if (Result.isSuccess(error)) {
    check(Object.is(error.success, Cause.squash(both)), "squash is the first error, whatever its value")
    check(Object.is(error.success, Option.getOrThrow(option)), "and it is the one of findErrorOption")
  } else {
    check(Cause.map(both, () => 1) === both, "map without a Fail gives the cause back")
  }
  if (Cause.hasFails(a)) check(Cause.map(a, (e) => e) !== a, "map with a Fail gives a new cause")
  check(Equal.equals(Cause.map(both, (e) => e), both), "map keeps annotations and other reasons")
}

export const annotationLaws = (i: Index, overwrite: boolean) => {
  const cause = makeCauses()[i]
  const first = Cause.annotate(cause, Context.make(Name, "x"), { overwrite })
  const known = Option.getOrUndefined(Context.getOption(Cause.annotations(cause), Name))
  const name = Option.getOrUndefined(Context.getOption(Cause.annotations(first), Name))
  check(name === (cause === Cause.empty ? undefined : overwrite ? "x" : known ?? "x"), "annotate keeps what is there")
  const second = Cause.annotate(first, Context.make(Size, 1))
  check(Option.getOrUndefined(Context.getOption(Cause.annotations(second), Name)) === name, "annotations add up")
  check(second.reasons.length === cause.reasons.length, "no reason is added")
  check(Object.is(Cause.squash(Cause.annotate(Cause.fail(cause), Context.make(Size, 1))), cause), "the error stays")
  check(Cause.annotate(cause, Context.empty()) === cause || cause.reasons.length > 0, "nothing to add")
}

/** An exit is an effect that ends with itself. */
export const exitLaws = (i: Index) => {
  const cause = makeCauses()[i]
  const failure = Exit.failCause(cause)
  const run = Effect.runSyncExit(failure)
  check(Exit.isFailure(run) && Equal.equals(run.cause, cause), "running an exit gives it back")
  check(Equal.equals(failure, Exit.failCause(cause)), "exits are equal when their causes are")
  check(!Equal.equals(failure, Exit.succeed(cause)), "a failure is no success")
  check(Exit.hasFails(failure) === Cause.hasFails(cause) && Exit.hasDies(failure) === Cause.hasDies(cause), "has*")
  check(Exit.hasInterrupts(failure) === Cause.hasInterrupts(cause), "hasInterrupts")
  check(Equal.equals(Exit.getCause(failure), Option.some(cause)), "getCause")
  check(Option.isNone(Exit.getSuccess(failure)) && Option.isNone(Exit.getCause(Exit.succeed(1))), "the other side")
  check(Equal.equals(Exit.findErrorOption(failure), Cause.findErrorOption(cause)), "findErrorOption")
  check(Exit.match(failure, { onSuccess: () => false, onFailure: (c) => c === cause }), "match")
  check(Equal.equals(Exit.asVoid(failure), failure), "asVoid keeps the failure")
  const success = Exit.succeed(cause)
  check(Exit.isSuccess(Exit.map(success, (c) => c)) && Exit.mapError(success, () => 1) === success, "map a success")
  check(Equal.equals(Exit.getSuccess(success), Option.some(cause)), "getSuccess")
  check(Equal.equals(Exit.asVoid(success), Exit.void), "asVoid drops the value")
  // A failure without reasons counts as a success: repros/bugs/data-exit-asvoidall-empty-cause.ts
  if (cause !== Cause.empty) {
    check(Equal.equals(Exit.asVoidAll([success, failure, Exit.void]), failure), "asVoidAll keeps the failure")
    check(Equal.equals(Effect.runSyncExit(Effect.failCause(cause)), failure), "failCause fails with the cause")
  }
}
