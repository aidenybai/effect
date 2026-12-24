// @heap 10000
// @mutant persistence/CircuitBreaker.ts :: if (entry === undefined || entry.generation !== generation) return undefined => if (entry === undefined) return undefined
// @mutant persistence/CircuitBreaker.ts :: if (entry.probing) { => if (false) {
import * as Context from "effect/Context"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as CircuitBreaker from "effect/persistence/CircuitBreaker"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { build } from "./build.ts"

type Call = "idle" | "counted" | "probe" | "stale"
type Mode = CircuitBreaker.State["_tag"]

const failures = 2
const openFor = 2
const world = new World()
const scope = Scope.makeUnsafe()
const store = build(world, Layer.buildWithScope(CircuitBreaker.layerStoreMemory(), scope))
const breaker = build(
  world,
  CircuitBreaker.make({
    tripPolicy: CircuitBreaker.consecutive(failures),
    openDuration: Duration.millis(openFor)
  }).pipe(Effect.provideContext(Context.add(store, Scope.Scope, scope)))
)

let mode: Mode = "Closed"
let left = 0
let streak = 0
let calls: ReadonlyArray<Call> = ["idle", "idle", "idle"]
let started = 0
let interrupts = 0
const settle: Array<(exit: Exit.Exit<void, string>) => void> = []
const fibers: Array<Fiber.Fiber<void, unknown>> = []

const observe = () => {
  const state = world.sync(Effect.orDie(breaker.state("key")))
  const hasChanged = mode !== state._tag && state._tag !== "HalfOpen"
  mode = state._tag
  left = state._tag === "Open" ? Duration.toMillis(state.retryAfter) : 0
  if (!hasChanged) return
  streak = 0
  calls = calls.map((call) => call === "idle" ? "idle" : "stale")
}

const end = (index: number, exit: "success" | "failure" | "interrupt") => {
  const call = calls[index]
  calls = calls.map((other, at) => at === index ? "idle" : other)
  if (call === "counted" && exit !== "interrupt") streak = exit === "success" ? 0 : streak + 1
  observe()
}

/** @fair */
export const start = () => {
  if (started >= 4 || calls[0] !== "idle" && calls[1] !== "idle") return
  const index = calls[0] === "idle" ? 0 : 1
  started++
  let hasRun = false
  const fiber = world.fork(breaker.execute(
    Effect.callback<void, string>((resume) => {
      hasRun = true
      settle[index] = resume
    }),
    { key: "key" }
  ))
  fibers[index] = fiber
  observe()
  if (hasRun) {
    const call = mode === "HalfOpen" ? "probe" : "counted"
    calls = calls.map((other, at) => at === index ? call : other)
  }
}

/** @fair */
export const succeed = (index: 0 | 1) => {
  if (calls[index] === "idle") return
  settle[index](Exit.void)
  end(index, "success")
}

export const fail = (index: 0 | 1) => {
  if (calls[index] === "idle") return
  settle[index](Exit.fail("no"))
  end(index, "failure")
}

export const interrupt = (index: 0 | 1) => {
  if (interrupts > 0 || calls[index] === "idle") return
  interrupts++
  fibers[index].interruptUnsafe()
  end(index, "interrupt")
}

/** @fair */
export const tick = () => {
  if (left === 0) return
  world.now++
  observe()
}

/** A call that ran has ended with the exit of its effect, so no call is stuck in the store. */
export const callsEnd = () =>
  calls.every((call, index) => call !== "idle" || index >= fibers.length || fibers[index].pollUnsafe() !== undefined)

/** @eventually */
export const everyCallEnds = () => started === 4 && calls.every((call) => call === "idle") && left === 0

/** @refines ./CircuitBreaker.tla */
export const refinesCircuitBreaker = () => ({ mode, left, streak, calls })
