// `Clock.monotonicTimeNanos` promises a monotonic time, to subtract readings of. With `TestClock` it goes
// back: each sleep moves it by the distance of two timestamps, which are rounded to a multiple of 244
// nanoseconds at the present date, and the end of `adjust` sets it to the exact duration, which can be less.
import * as Clock from "effect/Clock"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as TestClock from "effect/testing/TestClock"

const program = Effect.gen(function*() {
  yield* TestClock.setTime(1_800_000_000_000)
  const duration = Duration.nanos(BigInt(150))
  const sleeper = yield* Effect.forkChild(Effect.andThen(Effect.sleep(duration), Clock.monotonicTimeNanos))
  yield* TestClock.adjust(duration)
  const earlier = yield* Fiber.join(sleeper)
  const later = yield* Clock.monotonicTimeNanos
  return later - earlier
})

const elapsed = await Effect.runPromise(Effect.provide(program, TestClock.layer()))
console.log(`${elapsed} nanoseconds between two readings: expected 0 or more`)
process.exitCode = elapsed >= 0 ? 0 : 1
