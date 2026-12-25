// @mutant internal/effect.ts :: for (let i = arr.length - 1; i >= 0; i--) { => for (let i = 0; i < arr.length; i++) {
// @mutant internal/effect.ts :: return finalizer(scope.state.exit) => return void_
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

const count = 3
const world = new World()
const scope = Scope.makeUnsafe()
const at = [0, 0, 0]
let clock = 0
let late: Array<number> = []
let running: Array<number> = []
let done: Array<number> = []
let closers: Array<Fiber.Fiber<void>> = []
let interrupted = false

const finalizer = (id: number) =>
  Effect.suspend(() => {
    running = [...running, id]
    return Effect.andThen(
      Effect.yieldNow,
      Effect.sync(() => {
        running = running.filter((other) => other !== id)
        done = [...done, id]
      })
    )
  })

/** @fair */
export const add = () => {
  const id = clock + late.length
  if (id === count) return
  if (scope.state._tag === "Closed") late = [...late, id]
  else at[id] = ++clock
  world.fork(Scope.addFinalizer(scope, finalizer(id)))
}

/** @fair */
export const close = () => {
  if (closers.length < 2) closers = [...closers, world.fork(Scope.close(scope, Exit.void))]
}

export const interrupt = () => {
  if (interrupted || closers.length === 0) return
  interrupted = true
  closers[0].interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2 | 3) => {
  world.runTask(index)
}

/** @eventually */
export const runsEverything = () => done.length === count && closers.length === 2 && world.idle

/** @refines ./Scope.tla */
export const refinesScope = () => ({
  open: scope.state._tag !== "Closed",
  clock,
  at: { ...at },
  late: new Set(late),
  running: new Set(running),
  done: new Set(done)
})
