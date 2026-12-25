// @heap 10000
// @mutant http/Template.ts :: values[index] = primitiveToString(value) => values.push(primitiveToString(value))
// @mutant http/Template.ts :: buffer += primitiveToString(arg) => buffer = primitiveToString(arg)
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Template from "effect/http/Template"
import * as Option from "effect/Option"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

const world = new World()
const expected = "<p>1</p><p>2</p>-true-<b>34</b>.x"

const value = (text: string) => Effect.as(Effect.yieldNow, text)
let isFailing = false
const second = Effect.flatMap(Effect.yieldNow, () => isFailing ? Effect.fail("failed" as const) : Effect.succeed(2))

let whole: Fiber.Fiber<string, "failed"> | undefined = undefined
let parts: Fiber.Fiber<string, "failed"> | undefined = undefined
let isCancelled = false

/** Both ways to write a page, with values that come in any order. */
export const start = (fails: boolean) => {
  if (whole !== undefined) return
  isFailing = fails
  whole = world.fork(
    Template.make`<p>${value("1")}</p><p>${second}</p>-${true}-<b>${[3, "4"]}</b>${null}.${Option.some("x")}`
  )
  parts = world.fork(Stream.mkString(
    Template
      .stream`<p>${value("1")}</p><p>${second}</p>-${true}-<b>${Stream.make(3, "4")}</b>${null}.${Option.some("x")}`
  ))
}

export const cancel = () => {
  if (whole === undefined || isCancelled) return
  isCancelled = true
  world.sync(Effect.sync(() => {
    whole?.interruptUnsafe()
    parts?.interruptUnsafe()
  }))
}

/** @fair */
export const run = (index: 0 | 1 | 2 | 3) => {
  world.runTask(index)
}

const isRight = (fiber: Fiber.Fiber<string, "failed"> | undefined) => {
  const exit = fiber?.pollUnsafe()
  if (exit === undefined) return true
  return exit._tag === "Success" ? !isFailing && exit.value === expected : isFailing || isCancelled
}

/** The text has every value at its place, whichever comes first, and there is no text without all of them. */
export const writesInOrder = () => isRight(whole) && isRight(parts)

const isDone = () => whole?.pollUnsafe() !== undefined && parts?.pollUnsafe() !== undefined

/** @leadsTo isDone */
export const isStarted = () => whole !== undefined

export const endsWhenIdle = () => whole === undefined || !world.idle || isDone()
