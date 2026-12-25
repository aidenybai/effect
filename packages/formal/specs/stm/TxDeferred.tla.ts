// @mutant TxDeferred.ts :: if (O.isSome(current)) { => if (false) {
// @mutant TxDeferred.ts :: return yield* Effect.txRetry => return yield* Effect.never
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Option from "effect/Option"
import type * as Result from "effect/Result"
import * as TxDeferred from "effect/TxDeferred"
import { check, World } from "../../src/World.ts"

type Id = 0 | 1

const ids = [0, 1] as const
const world = new World()
const deferred = world.sync(TxDeferred.make<"value", "error">())
/** A fiber, or what it returned: a finished fiber would keep apart states that behave the same. */
const waiters: Array<Fiber.Fiber<"value", "error"> | Exit.Exit<"value", "error"> | undefined> = [undefined, undefined]
const getExit = (id: Id) => {
  const waiter = waiters[id]
  return Exit.isExit(waiter) ? waiter : waiter?.pollUnsafe()
}
const forget = () => {
  for (const id of ids) waiters[id] = getExit(id) ?? waiters[id]
}
const results: Array<boolean | undefined> = [undefined, undefined]
const isInterrupted = [false, false]

/** The waiters do the same, so the second starts second. @fair */
export const wait = (id: Id) => {
  if (id === 1 && waiters[0] === undefined) return
  if (waiters[id] === undefined) {
    waiters[id] = world.fork(Effect.andThen(Effect.yieldNow, TxDeferred.await(deferred)))
  }
}

/** The first completes with a value and the second with an error, in either order. @fair */
export const complete = (id: Id) => {
  if (results[id] !== undefined) return
  const exit = world.fork(
    id === 0 ? TxDeferred.succeed(deferred, "value") : TxDeferred.fail(deferred, "error")
  ).pollUnsafe()
  results[id] = exit?._tag === "Success" && exit.value
  forget()
}

export const interrupt = (id: Id) => {
  const waiter = waiters[id]
  if (isInterrupted[id] || waiter === undefined || Exit.isExit(waiter)) return
  isInterrupted[id] = true
  waiter.interruptUnsafe()
  forget()
}

/** @fair */
export const run = (index: 0 | 1) => {
  if (index < world.tasks.length) world.runTask(index)
  forget()
}

const getCode = (value: "value" | "error") => value === "value" ? 1 : 2
const getGot = (id: Id) => {
  const exit = getExit(id)
  if (exit === undefined) return 0
  if (exit._tag === "Success") return getCode(exit.value)
  const [reason] = exit.cause.reasons
  return reason._tag === "Fail" ? getCode(reason.error) : 0
}
const readResult = (result: Result.Result<"value", "error">) =>
  getCode(result._tag === "Success" ? result.success : result.failure)

/** @refines ./TxDeferred.tla Spec */
export const refinesTxDeferred = () => ({
  value: Option.match(deferred.ref.value, { onNone: () => 0, onSome: readResult }),
  waiting: new Set(ids.filter((id) => waiters[id] !== undefined && getExit(id) === undefined)),
  got: { 0: getGot(0), 1: getGot(1) }
})

/** Exactly the completion that counted returns true. */
export const tellsWhoCompletes = () => {
  const winners = ids.filter((id) => results[id])
  check(winners.length === (Option.isSome(deferred.ref.value) ? 1 : 0), "one winner")
  if (winners.length === 1) {
    check(Option.exists(deferred.ref.value, (result) => readResult(result) === winners[0] + 1), "the winner's result")
  }
}

/** @eventually */
export const finishes = () => ids.every((id) => getExit(id) !== undefined)
