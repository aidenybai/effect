// @mutant Logger.ts :: effect.andThen(effect.fiberInterrupt(fiber), flush) => effect.fiberInterrupt(fiber)
// @mutant Logger.ts :: const flush = effect.uninterruptible( => const flush = effect.interruptible(
// @mutant Logger.ts :: const arr = buffer => const arr = buffer.slice(0, 1)
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Logger from "effect/Logger"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

const maxLogs = 3
const world = new World()
const scope = Scope.makeUnsafe()

let logged = 0
let taken: ReadonlyArray<number> = []
let flushed: ReadonlyArray<number> = []
let flushing: { readonly entries: ReadonlyArray<number>; readonly finish: () => void } | undefined
let interruptedFlushes = 0
let emptyBatches = 0
let closing = false
let drained = false

const numbered = Logger.make<unknown, number>(({ message }) => (message as ReadonlyArray<number>)[0])

// The scope runs its finalizers in reverse order, so this one runs after the one of the logger.
world.sync(Scope.addFinalizer(
  scope,
  Effect.andThen(
    Effect.sync(() => {
      drained = true
    }),
    Effect.yieldNow
  )
))

const batched = (world.fork(
  Logger.batched(numbered, {
    window: 10,
    flush: (entries) =>
      Effect.callback<void>((resume) => {
        if (entries.length === 0) emptyBatches++
        if (closing) drained = true
        taken = [...taken, ...entries]
        flushing = { entries: [...entries], finish: () => resume(Effect.void) }
        return Effect.sync(() => {
          interruptedFlushes++
        })
      }).pipe(Effect.andThen(Effect.yieldNow))
  }).pipe(Effect.provideService(Scope.Scope, scope))
).pollUnsafe() as Exit.Success<Logger.Logger<unknown, void>>).value

const context = Context.add(world.context, Logger.CurrentLoggers, new Set([batched]))

let close: Fiber.Fiber<void> | undefined
let upto = 0

/** @fair */
export const log = () => {
  if (logged === maxLogs) return
  logged++
  Effect.runSyncWith(context)(Effect.log(logged))
}

/** @fair */
export const startClose = () => {
  if (closing) return
  closing = true
  upto = logged
  close = world.fork(Scope.close(scope, Exit.void))
}

/** @fair */
export const finishFlush = () => {
  if (flushing === undefined) return
  const { entries, finish } = flushing
  flushing = undefined
  flushed = [...flushed, ...entries]
  finish()
}

/** @fair */
export const runTask = (index: 0 | 1) => {
  world.runTask(index)
}

/** @fair */
export const runTimer = () => {
  world.runTimer()
  // The window is the only timer, and it's relative, so the clock can start again.
  if (world.timers.length === 0) world.now = 0
}

const isCounting = (entries: ReadonlyArray<number>) => entries.every((entry, index) => entry === index + 1)

/** Each entry is flushed once, in the order of the log calls. */
export const keepsTheOrder = () => isCounting(taken) && isCounting(flushed)

export const skipsEmptyWindows = () => emptyBatches === 0

/** A flush that runs is waited for. */
export const finishesEachFlush = () => interruptedFlushes === 0

const isClosed = () => close !== undefined && close.pollUnsafe() !== undefined

/** @eventually */
export const closes = () => isClosed()

/** @refines ./LoggerBatched.tla */
export const refinesLoggerBatched = () => ({
  logged,
  taken: taken.length,
  flushed: flushed.length,
  closing,
  upto,
  drained,
  closed: isClosed()
})
