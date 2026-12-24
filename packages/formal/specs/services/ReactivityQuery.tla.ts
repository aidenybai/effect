// @mutant reactivity/Reactivity.ts :: pending = true => pending = false
// @mutant reactivity/Reactivity.ts :: if (ran.has(run)) return => if (false) return
// @mutant reactivity/Reactivity.ts :: yield* Scope.addFinalizer(scope, Effect.sync(cancel)) => cancel.length
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Queue from "effect/Queue"
import * as Reactivity from "effect/reactivity/Reactivity"
import * as Scheduler from "effect/Scheduler"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

const limit = 3
const world = new World()
const reactivity = world.sync(Reactivity.make)
const scope = Scope.makeUnsafe()

/** How many times the keys of the query were invalidated, and what each run saw of it. */
let version = 0
let started = -1
let delivered = -1
let runs = 0
let isFailing = false
let isStopped = false

const results = world.sync(
  reactivity.query(
    { user: [1, 2] },
    Effect.gen(function*() {
      started = version
      runs++
      const seen = version
      yield* Effect.yieldNow
      if (isFailing) return yield* Effect.fail("failed")
      return seen
    })
  ).pipe(Effect.provideService(Scope.Scope, scope), Effect.provideService(Scheduler.Scheduler, world.scheduler))
)

/** Reads the results that arrived, in order. */
const drain = () => {
  for (;;) {
    const exit = Queue.takeUnsafe(results)
    if (exit === undefined) return
    if (Exit.isFailure(exit)) {
      isStopped = true
      return
    }
    if (exit.value < delivered) throw new Error("an old result came after a newer one")
    delivered = exit.value
  }
}

/** Every way to name a key of the query. */
export const invalidate = (keys: "collection" | "member" | "both" | "batch") => {
  if (version >= limit) return
  version++
  const before = runs
  switch (keys) {
    case "collection":
      world.sync(reactivity.invalidate(["user"]))
      break
    case "member":
      world.sync(reactivity.mutation(["user:2"], Effect.void))
      break
    case "both":
      world.sync(reactivity.invalidate({ user: [1, 2] }))
      break
    case "batch":
      world.sync(reactivity.withBatch(Effect.andThen(
        reactivity.invalidate(["user"]),
        Effect.andThen(
          Effect.sync(() => {
            if (runs !== before) throw new Error("the query ran in the middle of a batch")
          }),
          reactivity.invalidate(["user:1"])
        )
      )))
      break
  }
  if (runs > before + 1) throw new Error("one invalidation started two runs")
}

let hasFailedMutation = false

/** The member 3 and a failed mutation change nothing for the query. */
export const invalidateOther = () => {
  // Every fiber gets a new id, so an action that starts one must run a bounded number of times.
  if (hasFailedMutation) return
  hasFailedMutation = true
  const before = runs
  reactivity.invalidateUnsafe(["user:3", "other"])
  world.syncExit(reactivity.mutation(["user"], Effect.fail("failed")))
  if (runs !== before) throw new Error("the query ran for a key that it doesn't have")
}

export const fail = () => {
  isFailing = true
}

export const close = () => {
  if (isStopped) return
  world.fork(Scope.close(scope, Exit.void))
  isStopped = true
}

/** @fair */
export const run = (index: 0 | 1) => {
  if (world.runTask(index)) drain()
}

/**
 * No run starts after a failure or the end of the scope.
 *
 * @always
 */
export const stopsForGood = (before: { isStopped: boolean; runs: number }) => !before.isStopped || runs === before.runs

const isCurrent = () => isStopped || delivered === version

/** @leadsTo isCurrent */
export const isBehind = () => !isCurrent()

/** @refines ./ReactivityQuery.tla */
export const refinesQuery = () => {
  const status = isStopped ? "stopped" : delivered === started ? "idle" : "running"
  return { version, status, pending: status === "running" && started < version, started, delivered }
}
