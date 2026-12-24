// @mutant Channel.ts :: const close = Scope.close(childScope!, Exit.void) => const close = Effect.void
// The resources of Stream.flatMap, with Stream.take behind it, a pull that fails, and an interrupt at
// every point. Opening, pulling and closing each take a task of their own, so an interrupt can arrive
// in the middle of any of them.
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

type State = "new" | "open" | "closed"

const world = new World()
let limit = 0
let failure = 0
let outer: State = "new"
let inner: [State, State] = ["new", "new"]
let pulled = 0
let seen = 0
let failed = false
let interrupted = false
/** Whether a resource opened or closed twice. */
let isBroken = false
let fiber: Fiber.Fiber<void, "failed"> | undefined

const resource = (get: () => State, set: (state: State) => void) =>
  Effect.acquireRelease(
    Effect.andThen(
      Effect.yieldNow,
      Effect.sync(() => {
        if (get() !== "new") isBroken = true
        set("open")
      })
    ),
    () =>
      Effect.andThen(
        Effect.yieldNow,
        Effect.sync(() => {
          if (get() !== "open") isBroken = true
          set("closed")
        })
      )
  )

const pull = (element: number): Effect.Effect<number, "failed"> =>
  Effect.andThen(
    Effect.yieldNow,
    Effect.suspend(() => {
      if (element === failure) {
        failed = true
        return Effect.fail("failed" as const)
      }
      pulled = element
      return Effect.succeed(element)
    })
  )

const child = (index: 0 | 1) =>
  Stream.unwrap(Effect.as(
    resource(() => inner[index], (state) => {
      inner = index === 0 ? [state, inner[1]] : [inner[0], state]
    }),
    Stream.mapEffect(Stream.fromArrays([2 * index + 1], [2 * index + 2]), pull)
  ))

const stream = Stream.unwrap(Effect.as(
  resource(() => outer, (state) => {
    outer = state
  }),
  Stream.fromIterable([0, 1] as const)
))

/** @fair */
export const start = (take: 1 | 2 | 3 | 5, fails: 0 | 2 | 3) => {
  if (fiber !== undefined) return
  limit = take
  failure = fails
  fiber = world.fork(Stream.runForEach(Stream.take(Stream.flatMap(stream, child), take), () => {
    seen++
    return Effect.yieldNow
  }))
}

export const interrupt = () => {
  if (fiber === undefined || interrupted || fiber.pollUnsafe() !== undefined) return
  interrupted = true
  fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

/** @eventually */
export const finishes = () => fiber?.pollUnsafe() !== undefined

export const opensAndClosesOnce = () => !isBroken

/** @refines ./Scoped.tla */
export const refinesScoped = () => {
  const exit = fiber?.pollUnsafe()
  return {
    limit,
    failure,
    outer,
    inner,
    pulled,
    seen,
    failed,
    interrupted,
    result: exit === undefined
      ? "none"
      : exit._tag === "Success"
      ? "success"
      : exit.cause.reasons.some((reason) => reason._tag === "Interrupt")
      ? "interrupted"
      : "failure"
  }
}
