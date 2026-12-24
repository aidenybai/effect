// @mutant testing/TestClock.ts :: if (sleeps[mid].timestamp > end) low = mid + 1 => if (sleeps[mid].timestamp < end) low = mid + 1
// @mutant testing/TestClock.ts :: if (tracker.pending === 0) return Effect.yieldNow => if (tracker.pending >= 0) return Effect.void
// @mutant testing/TestClock.ts :: if (Arr.lastNonEmpty(sleeps).timestamp > endTimestamp) break => if (Arr.lastNonEmpty(sleeps).timestamp >= endTimestamp) break
import * as Clock from "effect/Clock"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Scope from "effect/Scope"
import * as TestClock from "effect/testing/TestClock"
import { World } from "../../src/World.ts"

type State = "new" | "asleep" | "awake" | "gone"

const world = new World()
const scope = world.sync(Scope.make())
const built = world.fork(Layer.buildWithScope(TestClock.layer(), scope)).pollUnsafe()
if (built?._tag !== "Success") throw new Error("The layer didn't build")
const context = built.value
const clock = context.mapUnsafe.get(Clock.Clock.key) as TestClock.TestClock

let states: Array<State> = ["new", "new", "new"]
let at = [0, 0, 0]
let sleepers: Array<Fiber.Fiber<void> | undefined> = [undefined, undefined]
let target = -1
let adjusts = 0
let wakesExactly = true

const setState = (id: number, state: State) => {
  states = states.map((other, index) => index === id - 1 ? state : other)
}

/** Sleeper 1 wakes a hop later than the others, and becomes sleeper 3 at once. */
const sleep = (id: number, duration: number): Effect.Effect<void> =>
  Effect.suspend(() => {
    setState(id, "asleep")
    at = at.map((other, index) => index === id - 1 ? clock.currentTimeMillisUnsafe() + duration : other)
    return Effect.sleep(duration).pipe(
      Effect.andThen(id === 1 ? Effect.yieldNow : Effect.void),
      Effect.andThen(Effect.suspend(() => {
        if (clock.currentTimeMillisUnsafe() !== at[id - 1]) wakesExactly = false
        setState(id, "awake")
        return id === 1 ? sleep(3, 1) : Effect.void
      }))
    )
  }).pipe(Effect.onInterrupt(() => Effect.sync(() => setState(id, "gone"))))

export const start = (id: 1 | 2, duration: 1 | 2) => {
  if (sleepers[id - 1] !== undefined || (id === 1 && duration === 2)) return
  const fiber = Effect.runForkWith(context)(sleep(id, duration))
  sleepers = sleepers.map((other, index) => index === id - 1 ? fiber : other)
}

export const interrupt = () => {
  if (states[1] === "asleep") sleepers[1]!.interruptUnsafe()
}

export const adjust = (duration: 1 | 3) => {
  if (target !== -1 || adjusts === 2) return
  adjusts++
  target = clock.currentTimeMillisUnsafe() + duration
  Effect.runForkWith(context)(Effect.andThen(
    TestClock.adjust(duration),
    Effect.sync(() => {
      target = -1
    })
  ))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

/**
 * The monotonic time agrees with the time while durations are whole milliseconds. It can go back
 * otherwise, see `repros/bugs/runtime-test-clock-goes-back.ts`.
 */
export const keepsMonotonic = () =>
  clock.monotonicTimeNanosUnsafe() === BigInt(clock.currentTimeMillisUnsafe()) * BigInt(1_000_000)

/** A sleeper observes the time that it asked for. */
export const wakesOnTime = () => wakesExactly

const ids = [1, 2, 3]

/** @refines ./TestClock.tla */
export const refinesTestClock = () => ({
  state: new Map(ids.map((id) => [id, states[id - 1]])),
  at: new Map(ids.map((id) => [id, at[id - 1]])),
  now: clock.currentTimeMillisUnsafe(),
  target
})
