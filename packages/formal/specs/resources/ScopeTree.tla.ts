// @mutant internal/effect.ts :: child.state = scope.state => child.state = constScopeEmpty
// @mutant internal/effect.ts :: exits = yield* fiberAwaitAll(fibers) => exits = []
// @mutant internal/effect.ts :: scopeRemoveFinalizerUnsafe(self.parent, self) => void 0
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

type Owner = "parent" | "child"

const world = new World()
const parent = Scope.makeUnsafe("parallel")
let child: Scope.Closeable | undefined
let childOfClosed = false
const added = { parent: 0, child: 0 }
let started: Array<string> = []
let ended: Array<string> = []
let owed: Array<string> = []
let closers: Array<{ readonly owner: Owner; readonly fiber: Fiber.Fiber<void> }> = []
let interrupted = false

/** @fair */
export const fork = () => {
  if (child !== undefined) return
  childOfClosed = parent.state._tag === "Closed"
  child = world.sync(Scope.fork(parent, "sequential"))
}

/** @fair */
export const add = (owner: Owner) => {
  const scope = owner === "parent" ? parent : child
  if (scope === undefined || added[owner] === (owner === "parent" ? 1 : 2)) return
  const name = `${owner}${added[owner]++}`
  world.fork(Scope.addFinalizer(
    scope,
    Effect.suspend(() => {
      started = [...started, name]
      return Effect.andThen(
        Effect.yieldNow,
        Effect.sync(() => {
          ended = [...ended, name]
        })
      )
    })
  ))
}

const close = (owner: Owner, scope: Scope.Closeable) => {
  if (closers.some((closer) => closer.owner === owner)) return
  closers = [...closers, { owner, fiber: world.fork(Scope.close(scope, Exit.void)) }]
}

/** @fair */
export const closeParent = () => {
  if (parent.state._tag === "Closed") return
  owed = [
    ...Array.from({ length: added.parent }, (_, index) => `parent${index}`),
    ...(child === undefined || child.state._tag === "Closed"
      ? []
      : Array.from({ length: added.child }, (_, index) => `child${index}`))
  ]
  close("parent", parent)
}

export const closeChild = () => {
  if (child !== undefined) close("child", child)
}

export const interruptParentCloser = () => {
  const closer = closers.find((closer) => closer.owner === "parent")
  if (interrupted || closer === undefined) return
  interrupted = true
  closer.fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

export const runsNothingTwice = () => started.every((name, index) => started.indexOf(name) === index)

export const runsNothingWhileOpen = () =>
  started.every((name) => (name.startsWith("parent") ? parent : child!).state._tag === "Closed")

export const closedParentClosesChild = () => !childOfClosed || child!.state._tag === "Closed"

export const closeWaitsForTheWholeTree = () => {
  const closer = closers.find((closer) => closer.owner === "parent")
  return closer === undefined || closer.fiber.pollUnsafe() === undefined || owed.every((name) => ended.includes(name))
}

export const openParentForgetsClosedChild = () => {
  if (child === undefined || child.state._tag !== "Closed" || parent.state._tag !== "Open") return true
  return parent.state.finalizerKey !== child && !parent.state.finalizers?.has(child)
}

/** @eventually */
export const runsEverything = () => ended.length === 3 && closers.some((closer) => closer.owner === "parent")
