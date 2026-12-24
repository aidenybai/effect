// @mutant Layer.ts :: if (--entry.observers > 0) return internalEffect.void => entry.observers--
// @mutant Layer.ts :: memoMap.map.delete(layer) => void 0
// @mutant Layer.ts :: if (deferred) Deferred.doneUnsafe(deferred, exit) => if (deferred && exit._tag === "Success") Deferred.doneUnsafe(deferred, exit)
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

interface Entry {
  readonly observers: number
  readonly scope: Scope.Closeable
}

type Phase = "new" | "building" | "built" | "failed"
type Finish = (outcome: "succeed" | "fail") => void

const Resource = Context.Service<number>("Resource")

const replace = <A>(array: ReadonlyArray<A>, index: number, value: A): Array<A> =>
  array.map((other, position) => position === index ? value : other)

// Three scopes ask one after the other for one layer, whose build waits and then opens a resource.
const world = new World()
const memoMap = Layer.makeMemoMapUnsafe()
const model = {
  phase: ["new", "new", "new"] as Array<Phase>,
  resources: ["new", "new", "new"] as Array<"new" | "open" | "released">,
  finishers: [undefined, undefined, undefined] as Array<Finish | undefined>,
  entries: [] as Array<Entry>,
  scopes: [Scope.makeUnsafe(), Scope.makeUnsafe(), Scope.makeUnsafe()],
  requests: [undefined, undefined, undefined] as Array<Fiber.Fiber<number, number> | undefined>,
  /** The build that each scope asked for. */
  joined: [-1, -1, -1],
  closed: [false, false, false],
  interrupted: [false, false, false],
  started: 0
}
let releasedOnce = true

const layer = Layer.effect(
  Resource,
  Effect.suspend(() => {
    const id = model.started++
    model.phase = replace(model.phase, id, "building")
    const wait = Effect.callback<void, number>((resume) => {
      model.finishers[id] = (outcome) => {
        model.phase = replace(model.phase, id, outcome === "fail" ? "failed" : "built")
        resume(outcome === "fail" ? Effect.fail(id) : Effect.void)
      }
    })
    return Effect.andThen(
      Effect.onInterrupt(wait, () =>
        Effect.sync(() => {
          model.phase = replace(model.phase, id, "failed")
        })),
      Effect.acquireRelease(
        Effect.sync(() => {
          model.resources = replace(model.resources, id, "open")
          return id
        }),
        () =>
          Effect.sync(() => {
            releasedOnce = releasedOnce && model.resources[id] === "open"
            model.resources = replace(model.resources, id, "released")
          })
      )
    )
  })
)

const currentEntry = (): Entry | undefined => (memoMap as any).map.get(layer)

const isWaiting = (scope: number) => model.requests[scope] !== undefined && !model.requests[scope]!.pollUnsafe()

/** @fair */
export const request = () => {
  const scope = model.requests.indexOf(undefined)
  if (scope === -1) return
  model.requests[scope] = world.fork(
    Effect.map(Layer.buildWithMemoMap(layer, memoMap, model.scopes[scope]), (context) => Context.get(context, Resource))
  )
  const entry = currentEntry()
  if (entry !== undefined && !model.entries.includes(entry)) model.entries.push(entry)
  model.joined = replace(model.joined, scope, entry === undefined ? -1 : model.entries.indexOf(entry))
}

const finishWith = (build: number, outcome: "succeed" | "fail") => {
  const finisher = model.finishers[build]
  model.finishers[build] = undefined
  if (model.phase[build] === "building") finisher?.(outcome)
}

/** @fair */
export const finish = (build: 0 | 1 | 2) => {
  finishWith(build, "succeed")
}

export const fail = (build: 0 | 1 | 2) => {
  finishWith(build, "fail")
}

export const interrupt = (scope: 0 | 1 | 2) => {
  if (!isWaiting(scope) || model.interrupted.includes(true)) return
  model.interrupted = replace(model.interrupted, scope, true)
  model.requests[scope]!.interruptUnsafe()
}

export const close = (scope: 0 | 1 | 2) => {
  if (model.requests[scope] === undefined || model.closed[scope]) return
  model.closed = replace(model.closed, scope, true)
  world.fork(Scope.close(model.scopes[scope], Exit.void))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** A resource is open exactly while an open scope owns the build that opened it, and is released once. */
export const isOpenWhileOwned = () =>
  releasedOnce &&
  (world.tasks.length > 0 ||
    model.resources.every((resource, build) =>
      (resource === "open") === (model.phase[build] === "built" && owners(build).size > 0)
    ))

const owners = (build: number) =>
  new Set(
    model.joined.flatMap((joined, scope) =>
      joined === build && model.phase[build] !== "failed" && !model.closed[scope] && !model.interrupted[scope]
        ? [scope]
        : []
    )
  )

/** Everybody who shares a build gets its result. */
export const isShared = () =>
  model.requests.every((fiber, scope) => {
    const exit = fiber?.pollUnsafe()
    if (exit === undefined || model.interrupted[scope]) return true
    const build = model.joined[scope]
    return exit._tag === "Success"
      ? model.phase[build] === "built" && exit.value === build
      : model.phase[build] === "failed"
  })

/** @eventually */
export const finishes = () => model.requests.every((fiber) => fiber?.pollUnsafe() !== undefined)

/** @refines ./MemoMap.tla */
export const refinesMemoMap = () => ({
  phase: { ...model.phase },
  open: {
    ...model.phase.map((_, build) => build < model.entries.length && model.entries[build].scope.state._tag !== "Closed")
  },
  observers: { ...model.phase.map((_, build) => owners(build)) },
  count: { ...model.phase.map((_, build) => build < model.entries.length ? model.entries[build].observers : 0) },
  waiting: {
    ...model.phase.map((_, build) =>
      new Set(model.joined.flatMap((joined, scope) => joined === build && isWaiting(scope) ? [scope] : []))
    )
  },
  entry: new Set(currentEntry() === undefined ? [] : [model.entries.indexOf(currentEntry()!)]),
  closed: new Set(model.closed.flatMap((closed, scope) => closed ? [scope] : []))
})
