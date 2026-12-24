// @mutant Effect.ts :: if (state && !completedTransactions.has(state)) { => if (false) {
// @mutant Effect.ts :: if (state && !completedTransactions.has(state)) { => if (state) {
// @mutant Effect.ts :: if (!mutable.retry) return void_ => if (!mutable.retry) return sync(() => commitTransaction(fiber, mutable))
import * as Effect from "effect/Effect"
import type * as Exit from "effect/Exit"
import * as Fiber from "effect/Fiber"
import * as TxRef from "effect/TxRef"
import { check, World } from "../../src/World.ts"

const world = new World()
const x = TxRef.makeUnsafe(0)
const y = TxRef.makeUnsafe(0)

const add = (ref: TxRef.TxRef<number>) => TxRef.update(ref, (n) => n + 1).pipe(Effect.andThen(Effect.yieldNow))

type Ending = "succeeds" | "outerFails" | "nestedFails" | "nestedFailureIsCaught" | "nestedRetries"

/** The outer transaction adds 1 to `x`, and the nested one adds 1 to `y`. */
const nest = (ending: Ending) =>
  Effect.tx(Effect.gen(function*() {
    yield* Effect.yieldNow
    yield* add(x)
    const nested = Effect.tx(Effect.gen(function*() {
      yield* add(y)
      if (ending === "nestedRetries" && (yield* TxRef.get(y)) === 1) return yield* Effect.txRetry
      if (ending === "nestedFails" || ending === "nestedFailureIsCaught") return yield* Effect.fail("nested")
    }))
    yield* ending === "nestedFailureIsCaught" ? Effect.ignore(nested) : nested
    if (ending === "outerFails") return yield* Effect.fail("outer")
  }))

/** The child inherits the transaction of its parent, which can be over when the child uses the refs. */
const forkInside = Effect.gen(function*() {
  const child = yield* Effect.tx(Effect.forkDetach(
    Effect.yieldNow.pipe(Effect.andThen(Effect.tx(Effect.andThen(add(x), add(y)))))
  ))
  yield* Fiber.join(child)
})

let first: { readonly ending: Ending; readonly fiber: Fiber.Fiber<void, string> } | undefined = undefined
let second: Fiber.Fiber<void> | undefined = undefined
let interrupts = 0

/** @fair */
export const forkNested = (ending: Ending) => {
  if (first === undefined) first = { ending, fiber: world.fork(nest(ending)) }
}

/** @fair */
export const forkSecond = (usesChild: boolean) => {
  if (second !== undefined) return
  second = world.fork(usesChild ? forkInside : Effect.tx(Effect.andThen(add(x), add(y))))
}

export const interruptNested = () => {
  if (first === undefined || interrupts > 0 || first.fiber.pollUnsafe() !== undefined) return
  interrupts++
  first.fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  if (index < world.tasks.length) world.runTask(index)
}

const isSuccess = (exit: Exit.Exit<unknown, unknown> | undefined) => exit?._tag === "Success"

/** Nobody ever finds the write of an outer transaction without that of its nested one, or the other way around. */
export const commitsTogether = () => {
  check(x.value === y.value, "both or neither")
}

/** A caught failure keeps what the nested transaction wrote; every other failure or interruption takes back both. */
export const countsCommits = () => {
  const exit = first?.fiber.pollUnsafe()
  if (exit === undefined || second?.pollUnsafe() === undefined) return
  check(x.value === (isSuccess(exit) ? 2 : 1), "counts the commits")
  if (interrupts === 0) {
    check(
      isSuccess(exit) === (first!.ending !== "outerFails" && first!.ending !== "nestedFails"),
      "fails when it should"
    )
  }
}

/** A nested `txRetry` makes the whole transaction wait, and the other commit wakes it. @eventually */
export const finishes = () => first?.fiber.pollUnsafe() !== undefined && isSuccess(second?.pollUnsafe())
