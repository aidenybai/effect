// @mutant internal/effect.ts :: fiber.supervisor?.onUnblock(fiber) => void 0
// @mutant Supervisor.ts :: !members.includes(member) => true
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Supervisor from "effect/Supervisor"
import { World } from "../../src/World.ts"

type Phase = "new" | "running" | "blocked" | "ended"

const world = new World()
let phases: ReadonlyArray<Phase> = ["new", "new", "new"]
let mirrored: ReadonlyArray<Phase> = ["new", "new", "new"]
let known: ReadonlyArray<Fiber.Fiber<unknown, unknown>> = []
let isOrdered = true
let hasParent = true
let endsFirst = true
let root: Fiber.Fiber<void> | undefined
let isInterrupted = false
let other: "none" | "success" | "failure" = "none"

const move = (fiber: Fiber.Fiber<unknown, unknown>, from: ReadonlyArray<Phase>, to: Phase) => {
  const index = known.indexOf(fiber)
  if (index === -1 || !from.includes(phases[index])) isOrdered = false
  phases = phases.map((phase, other) => other === index ? to : phase)
}

const first: Supervisor.Supervisor = {
  onStart: (fiber, parent) => {
    // The root has no parent, and the two others are its children.
    if (known.length === 0 ? parent !== undefined : parent !== known[0]) hasParent = false
    known = [...known, fiber]
    move(fiber, ["new"], "running")
  },
  onEnd: (fiber, exit) => {
    move(fiber, ["running"], "ended")
    if (fiber === known[1]) other = exit._tag === "Success" ? "success" : "failure"
  },
  onBlock: (fiber) => move(fiber, ["running"], "blocked"),
  onUnblock: (fiber) => move(fiber, ["blocked"], "running")
}

const mirror = (fiber: Fiber.Fiber<unknown, unknown>, to: Phase) => {
  const index = known.indexOf(fiber)
  mirrored = mirrored.map((phase, other) => other === index ? to : phase)
}

const second: Supervisor.Supervisor = {
  onStart: (fiber) => mirror(fiber, "running"),
  onEnd: (fiber) => mirror(fiber, "ended"),
  onBlock: (fiber) => mirror(fiber, "blocked"),
  onUnblock: (fiber) => mirror(fiber, "running")
}

// `first` counts once, though it is combined twice.
const supervisor = Supervisor.combine(Supervisor.combine(first, second), first)

/** The root joins one child, and its end interrupts the other one. */
const main = Effect.gen(function*() {
  const child = yield* Effect.forkChild(Effect.yieldNow)
  yield* Effect.forkChild(Effect.never)
  yield* Effect.exit(Effect.callback<void>((resume) =>
    Effect.sync(child.addObserver(() => {
      if (phases[1] !== "ended") endsFirst = false
      resume(Effect.void)
    }))
  ))
})

/** @fair */
export const start = () => {
  if (root !== undefined) return
  root = Effect.runForkWith(Context.add(world.context, Supervisor.Supervisor, supervisor))(main, {
    scheduler: world.scheduler
  })
}

export const interrupt = () => {
  if (root === undefined || isInterrupted) return
  isInterrupted = true
  root.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** A fiber starts, blocks and goes on in turns, and ends once, while it isn't blocked. */
export const reportsInOrder = () => isOrdered

export const reportsParents = () => hasParent

/** `onEnd` comes before the observers of the fiber. */
export const endsBeforeObservers = () => endsFirst

/** Every supervisor of a combination gets every event. */
export const combinesAll = () => phases.every((phase, index) => phase === mirrored[index])

/** With no task left, a fiber that hasn't ended is blocked. */
export const knowsBlocked = () => world.tasks.length > 0 || phases.every((phase) => phase !== "running")

export const reportsExit = () => other !== "failure" || isInterrupted

/** @eventually */
export const reportsEveryEnd = () => root !== undefined && phases.every((phase) => phase === "ended" || phase === "new")
