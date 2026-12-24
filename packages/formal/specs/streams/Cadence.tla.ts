// @mutant Schedule.ts :: const runningBehind = meta.now > (lastRun + window) => const runningBehind = false
// @mutant Schedule.ts :: const delay = Duration.millis(window - (meta.elapsed % window)) => const delay = Duration.millis(window)
// @mutant internal/schedule.ts :: attempt <= options.times! => attempt < options.times!
// The loops of Effect.repeat, Effect.retry and Effect.schedule on the virtual clock: a run takes 0 to 3
// ms with an interval of 2 ms, ends the loop, or is interrupted while it is active or waits.
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Schedule from "effect/Schedule"
import { World } from "../../src/World.ts"

type Op = "repeat" | "retry" | "schedule"
type Mode = "spaced" | "fixed" | "windowed"

const interval = 2
const times = 2

const world = new World()
let op: Op | "none" = "none"
let mode: Mode | "none" = "none"
let base = 0
let steps = 0
let at = 0
let runs: Array<readonly [number, number]> = []
let active = 0
let resume: ((ends: boolean) => void) | undefined
let fiber: Fiber.Fiber<unknown, unknown> | undefined

const settle = () => {
  while (world.runBatch());
}

/** One run, which the actions end. It fails for `retry` where it succeeds for the others. */
const run = (retried: boolean) =>
  Effect.callback<string, string>((done) => {
    const started = world.now
    active++
    at = started
    resume = (ends) => {
      runs = [...runs, [started, world.now]]
      done(ends === retried ? Effect.succeed("ok") : Effect.fail("no"))
    }
    return Effect.void
  }).pipe(Effect.onExit(() =>
    Effect.sync(() => {
      active--
      resume = undefined
    })
  ))

const observed = (which: Mode) =>
  Schedule.tap(
    which === "spaced" ? Schedule.spaced(interval) : which === "fixed"
      ? Schedule.fixed(interval)
      : Schedule.windowed(interval),
    ({ attempt, duration, now }) =>
      Effect.sync(() => {
        if (attempt === 1) base = now
        if (attempt > times) return
        steps = attempt
        at = now + (duration as any).value.millis
      })
  )

export const start = (which: Op, cadence: Mode) => {
  if (fiber !== undefined) return
  op = which
  mode = cadence
  const schedule = observed(cadence)
  fiber = world.fork<unknown, unknown>(
    which === "repeat"
      ? Effect.repeat(run(false), { schedule, times })
      : which === "retry"
      ? Effect.retry(run(true), { schedule, times })
      : Effect.schedule(run(false), Schedule.upTo(schedule, { times }))
  )
  settle()
}

export const finish = (cost: 0 | 1 | 2 | 3) => {
  if (resume === undefined) return
  world.now += cost
  resume(false)
  settle()
}

export const quit = () => {
  if (resume === undefined) return
  world.now += 1
  resume(true)
  settle()
}

export const wake = () => {
  if (world.runTimer()) settle()
}

export const interrupt = () => {
  if (fiber === undefined || fiber.pollUnsafe() !== undefined) return
  fiber.interruptUnsafe()
  settle()
}

const phase = () => {
  if (fiber === undefined) return "idle"
  const exit = fiber.pollUnsafe()
  if (exit === undefined) return active === 1 ? "running" : "waiting"
  if (Exit.isFailure(exit) && Cause.hasInterrupts(exit.cause)) return "interrupted"
  return Exit.isSuccess(exit) === (op === "retry") ? "quit" : "exhausted"
}

export const leavesNothingBehind = () =>
  fiber === undefined || fiber.pollUnsafe() === undefined || (active === 0 && world.idle)

export const waitsOnOneTimer = () => phase() !== "waiting" || world.timers.length === 1

/** @refines ./Cadence.tla */
export const refinesCadence = () => ({ op, mode, phase: phase(), base, steps, at, runs })
