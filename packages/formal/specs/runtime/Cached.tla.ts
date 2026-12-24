// @mutant internal/effect.ts :: if (--run.awaiters > 0 || run.done) return => if (run.done) return
// @mutant internal/effect.ts :: if (exitHasInterrupts(exit_)) return => void 0
// @mutant internal/effect.ts :: if (current === run) current = undefined => void 0
// @mutant internal/effect.ts :: fiber.getRef(ClockRef).currentTimeMillisUnsafe() < expiresAt => fiber.getRef(ClockRef).currentTimeMillisUnsafe() <= expiresAt
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"

type Run = "new" | "running" | "done" | "interrupted"

const world = new World()
let runs: Array<Run> = ["new", "new", "new"]
let runFibers: Array<Fiber.Fiber<unknown, unknown> | undefined> = [undefined, undefined, undefined]
let detached: Array<number> = []
let stored = 0
let callers: Array<Fiber.Fiber<number, number> | undefined> = [undefined, undefined, undefined]
let joined = [0, 0, 0]
let left: Array<number> = []
let isReset = false

const ids = [1, 2, 3]
const timeToLive = 5

const setRun = (id: number, state: Run) => {
  runs = runs.map((other, index) => index === id - 1 ? state : other)
}
const isAsked = (id: number) => (runFibers[id - 1] as any)?._interruptedCause !== undefined
const getRun = (id: number) => runs[id - 1] === "running" && isAsked(id) ? "abandoned" : runs[id - 1]
const getCurrent = () => ids.find((id) => getRun(id) === "running" && !detached.includes(id)) ?? 0

/**
 * Run 1 fails, run 2 interrupts itself, and run 3 succeeds. A run takes a task to clean up after an
 * interrupt.
 */
const source: Effect.Effect<number, number> = Effect.withFiber((fiber) => {
  const id = runs.indexOf("new") + 1
  setRun(id, "running")
  runFibers = runFibers.map((other, index) => index === id - 1 ? fiber : other)
  return Effect.andThen(Effect.yieldNow, id === 1 ? Effect.fail(id) : id === 2 ? Effect.interrupt : Effect.succeed(id))
    .pipe(
      Effect.onInterrupt(() => Effect.yieldNow),
      Effect.onExit(() =>
        Effect.sync(() => {
          if (id !== 2 && !isAsked(id) && !detached.includes(id)) {
            stored = id
          }
          setRun(id, id === 2 || isAsked(id) ? "interrupted" : "done")
        })
      )
    )
})

const [cached, invalidateCached] = world.sync(Effect.cachedInvalidateWithTTL(source, timeToLive))

export const call = (id: 1 | 2 | 3) => {
  if (callers[id - 1] !== undefined || (id > 1 && callers[id - 2] === undefined)) return
  const known = getCurrent() || stored
  const fiber = world.fork(cached)
  callers = callers.map((other, index) => index === id - 1 ? fiber : other)
  joined = joined.map((other, index) => index === id - 1 ? known || getCurrent() : other)
}

export const leave = (id: 1 | 2 | 3) => {
  const fiber = callers[id - 1]
  if (fiber === undefined || left.length === 2 || left.includes(id) || fiber.pollUnsafe() !== undefined) return
  left = [...left, id]
  fiber.interruptUnsafe()
}

export const invalidate = () => {
  if (isReset) return
  isReset = true
  if (getCurrent() !== 0) detached = [...detached, getCurrent()]
  stored = 0
  world.sync(invalidateCached)
}

/** Moves the clock to the instant at which a result from the start expires. */
export const expire = () => {
  if (isReset) return
  isReset = true
  world.now = timeToLive
  stored = 0
}

/** @fair */
export const runTask = (index: 0 | 1) => {
  world.runTask(index)
}

const getCaller = (id: number) => {
  const fiber = callers[id - 1]
  if (fiber === undefined) return "new"
  const isOver = fiber.pollUnsafe() !== undefined
  if (left.includes(id)) return isOver ? "gone" : "leaving"
  return isOver ? "done" : "waiting"
}

/** A caller gets the exit of the run that it joined. */
export const returnsShared = () =>
  ids.every((id) => {
    const exit = callers[id - 1]?.pollUnsafe()
    if (exit === undefined || left.includes(id)) return true
    if (exit._tag === "Success") return exit.value === joined[id - 1]
    const reason = exit.cause.reasons[0]
    return reason._tag === "Fail" ? joined[id - 1] === reason.error : joined[id - 1] === 2
  })

/** @refines ./Cached.tla */
export const refinesCached = () => ({
  run: new Map(ids.map((id) => [id, getRun(id)])),
  detached: new Set(detached),
  current: getCurrent(),
  stored,
  caller: new Map(ids.map((id) => [id, getCaller(id)])),
  joined: new Map(joined.map((id, index) => [index + 1, id]))
})
