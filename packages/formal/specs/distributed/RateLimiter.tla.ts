// @heap 10000
// @mutant persistence/RateLimiter.ts :: if (options.allowOverflow || newTokenCount >= 0) { => if (true) {
// @mutant persistence/RateLimiter.ts :: counter.expiresAt = now + refillRateMillis * options.limit => counter.expiresAt = now + refillRateMillis * options.tokens
// @mutant persistence/RateLimiter.ts :: const windowNumber = Math.floor((count - 1) / options.limit) => const windowNumber = Math.floor(count / (options.limit + 1))
import * as Context from "effect/Context"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as RateLimiter from "effect/persistence/RateLimiter"
import * as Scope from "effect/Scope"
import { check, World } from "../../src/World.ts"
import { build } from "./build.ts"

type Scenario = "none" | "window" | "bucket" | "delay"

const limit = 2
const window = 4
const refill = window / limit
const world = new World()
const limiter = Context.get(
  build(
    world,
    Layer.buildWithScope(
      RateLimiter.layer.pipe(Layer.provide(RateLimiter.layerStoreMemory)),
      Scope.makeUnsafe()
    )
  ),
  RateLimiter.RateLimiter
)
// The store removes expired entries once a minute, long after the times of this model, and would do so for ever.
world.timers = []

let scenario: Scenario = "none"
let requests = 0
let retryAt = 0
let grants: ReadonlyArray<number> = []
let interrupts = 0
const fibers: Array<Fiber.Fiber<void, unknown>> = []

export const choose = (next: "window" | "bucket" | "delay") => {
  if (scenario === "none") scenario = next
}

export const tick = () => {
  if (scenario !== "none" && scenario !== "delay" && world.now < 5) world.now++
}

export const request = (tokens: 1 | 2) => {
  if (scenario !== "window" && scenario !== "bucket" || requests >= 3) return
  requests++
  const exit = world.syncExit(limiter.consume({
    key: "key",
    algorithm: scenario === "window" ? "fixed-window" : "token-bucket",
    window: Duration.millis(window),
    limit,
    tokens
  }))
  if (Exit.isSuccess(exit)) {
    check(Duration.toMillis(exit.value.delay) === 0, "a granted request doesn't wait")
    grants = tokens === 1 ? [...grants, world.now] : [...grants, world.now, world.now]
    retryAt = 0
    return
  }
  check(retryAt === 0 || world.now < retryAt || tokens === 2, "a request for one token is granted after retryAfter")
  const error = Exit.findErrorOption(exit)
  if (error._tag !== "Some" || error.value.reason._tag !== "RateLimitExceeded") throw new Error("another error")
  const retryAfter = Duration.toMillis(error.value.reason.retryAfter)
  check(retryAfter > 0 && retryAfter <= window, "retryAfter is within one window")
  if (tokens === 1) retryAt = world.now + retryAfter
}

/** @fair */
export const start = () => {
  if (scenario !== "delay" || fibers.length === 3) return
  fibers.push(world.fork(
    RateLimiter.sleep(limiter, {
      key: "key",
      algorithm: "fixed-window",
      window: Duration.millis(window),
      limit: 1
    }).pipe(Effect.flatMap(() =>
      Effect.sync(() => {
        grants = [...grants, world.now]
      })
    ))
  ))
}

export const interrupt = (index: 0 | 1) => {
  if (interrupts > 0 || index >= fibers.length || fibers[index].pollUnsafe() !== undefined) return
  interrupts++
  fibers[index].interruptUnsafe()
}

/** @fair */
export const timer = () => {
  if (scenario === "delay") world.runTimer()
}

const countSince = (from: number, length: number) => grants.filter((at) => at >= from && at < from + length).length

/** A window opens at its first grant, so no window starts at a grant and has more than `limit` unless an earlier one overlaps it. */
export const windowHolds = () =>
  scenario !== "window" || grants.every((at, index) => {
    const isFirst = grants.slice(0, index).every((other) => other + window <= at)
    return !isFirst || countSince(at, window) <= limit
  })

/** The bound that TokenBucketProofs.tla proves for every interval. */
export const bucketHolds = () =>
  scenario !== "bucket" ||
  grants.every((from) =>
    grants.every((to) => to < from || countSince(from, to - from + 1) * refill < limit * refill + (to - from) + refill)
  )

/** With a limit of one, starts are a whole window apart. */
export const delaysHold = () =>
  scenario !== "delay" || grants.every((at, index) => index === 0 || at - grants[index - 1] >= window)

// @ts-expect-error only the tag below uses it
const isDone = () => fibers.length === 3 && fibers.every((fiber) => fiber.pollUnsafe() !== undefined)

/** @leadsTo isDone */
export const delays = () => scenario === "delay"
