/**
 * Runs real Effect fibers under a scheduler and a clock whose every choice is
 * an action of the model, so tla-ts explores all of them.
 *
 * @since 4.0.0
 */
import * as Clock from "effect/Clock"
import * as Context from "effect/Context"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import type * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"

interface Timer {
  readonly at: number
  readonly resume: () => void
}

/**
 * @since 4.0.0
 */
export class World {
  tasks: Array<() => void> = []
  timers: Array<Timer> = []
  now = 0

  readonly scheduler = {
    executionMode: "async" as const,
    shouldYield: () => false,
    makeDispatcher: () => ({
      scheduleTask: (task: () => void) => {
        this.tasks.push(task)
      },
      flush: () => {}
    })
  }

  readonly clock: Clock.Clock = {
    currentTimeMillisUnsafe: () => this.now,
    currentTimeMillis: Effect.sync(() => this.now),
    currentTimeNanosUnsafe: () => BigInt(this.now) * BigInt(1_000_000),
    currentTimeNanos: Effect.sync(() => BigInt(this.now) * BigInt(1_000_000)),
    monotonicTimeNanosUnsafe: () => BigInt(this.now) * BigInt(1_000_000),
    monotonicTimeNanos: Effect.sync(() => BigInt(this.now) * BigInt(1_000_000)),
    sleep: (duration) => {
      const millis = Duration.toMillis(duration)
      if (millis <= 0) return Effect.yieldNow
      if (!Number.isFinite(millis)) return Effect.never
      return Effect.callback<void>((resume) => {
        const timer: Timer = { at: this.now + millis, resume: () => resume(Effect.void) }
        this.timers.push(timer)
        return Effect.sync(() => {
          this.timers = this.timers.filter((other) => other !== timer)
        })
      })
    }
  }

  readonly context: Context.Context<never> = Context.make(Clock.Clock, this.clock)

  /** Starts a fiber, which runs until it first suspends. */
  fork<A, E>(effect: Effect.Effect<A, E>): Fiber.Fiber<A, E> {
    return Effect.runForkWith(this.context)(effect, { scheduler: this.scheduler })
  }

  /** Runs an effect that never suspends, and returns its value. */
  sync<A, E>(effect: Effect.Effect<A, E>): A {
    return Effect.runSyncWith(this.context)(effect)
  }

  /** Runs an effect that never suspends, and returns its exit. */
  syncExit<A, E>(effect: Effect.Effect<A, E>): Exit.Exit<A, E> {
    return Effect.runSyncExitWith(this.context)(effect)
  }

  /** Runs one scheduled task, in any order. Returns whether there was one at `index`. */
  runTask(index: number): boolean {
    if (index >= this.tasks.length) return false
    const task = this.tasks[index]
    this.tasks = this.tasks.filter((_, other) => other !== index)
    task()
    return true
  }

  /** Runs every task scheduled so far in the order the default scheduler does. */
  runBatch(): boolean {
    if (this.tasks.length === 0) return false
    const batch = this.tasks
    this.tasks = []
    for (const task of batch) task()
    return true
  }

  /** Moves the clock to the next timer and fires it. Returns whether there was one. */
  runTimer(): boolean {
    let next: Timer | undefined
    for (const timer of this.timers) {
      if (next === undefined || timer.at < next.at) next = timer
    }
    if (next === undefined) return false
    this.timers = this.timers.filter((other) => other !== next)
    this.now = next.at
    next.resume()
    return true
  }

  /** Whether no task or timer is left to run. */
  get idle(): boolean {
    return this.tasks.length === 0 && this.timers.length === 0
  }
}

/**
 * Fails the check with `message` unless `condition` holds.
 *
 * tla-ts ignores the boolean that a check with parameters returns, so a law
 * throws instead.
 *
 * @since 4.0.0
 */
export const check = (condition: boolean, message: string): void => {
  if (condition) return
  // tla-ts can't show every character, and a message that it can't show hides the failure.
  throw new Error(message.replace(/[^\x20-\x7e]/g, (unit) => `\\u${unit.charCodeAt(0).toString(16).padStart(4, "0")}`))
}
