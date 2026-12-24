// The laws of Pull.tla for every cause of at most three reasons.
// @mutant Pull.ts :: done ??= reason.error => done = reason.error
// @mutant Pull.ts :: } else if (reason._tag !== "Interrupt") { => } else if (reason._tag === "Fail") {
// @mutant Pull.ts :: cause.reasons.filter((reason) => cause.reasons.slice(1).filter((reason)
import * as Exit from "effect/Exit"
import * as Pull from "effect/Pull"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"
import { type Code, isDone, isReal, makeCause } from "./Causes.ts"

const keeps = (actual: ReadonlyArray<unknown>, expected: ReadonlyArray<unknown>) =>
  actual.length === expected.length && actual.every((reason, index) => reason === expected[index])

export const separatesTheEnd = (first: Code, second: Code, third: Code) => {
  const codes = [first, second, third].filter((code) => code !== 0)
  const cause = makeCause(codes)
  const firstDone = codes.find(isDone)
  const isEnd = firstDone !== undefined && !codes.some(isReal)
  const kept = cause.reasons.filter((_, index) => !isDone(codes[index]))

  const done = Pull.filterDone(cause)
  const leftover = Pull.filterDoneLeftover(cause)
  const exit = Pull.doneExitFromCause(cause)
  if (isEnd) {
    check(Result.isSuccess(done) && done.success.value === firstDone, "ends with the first value")
    check(Result.isSuccess(leftover) && leftover.success === firstDone, "gives the leftover")
    check(Exit.isSuccess(exit) && exit.value === firstDone, "succeeds")
  } else {
    check(Result.isFailure(done) && keeps(done.failure.reasons, kept), "keeps every other reason in order")
    check(Result.isFailure(leftover) && keeps(leftover.failure.reasons, kept), "fails without a leftover")
    check(Exit.isFailure(exit) && keeps(exit.cause.reasons, kept), "fails with the rest")
  }
  check(Pull.isDoneCause(cause) === (firstDone !== undefined), "finds a done reason")
  check(Result.isSuccess(Pull.filterNoDone(cause)) === (firstDone === undefined), "is the inverse")
  check(cause.reasons.every((reason, index) => Pull.isDoneFailure(reason) === isDone(codes[index])), "tells them apart")
}
