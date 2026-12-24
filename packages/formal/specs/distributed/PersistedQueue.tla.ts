// @heap 10000
// @mutant persistence/PersistedQueue.ts :: if (existing !== undefined) { => if (false) {
// @mutant persistence/PersistedQueue.ts :: entry.attempts -= 1 => entry.attempts -= 0
// @mutant persistence/PersistedQueue.ts :: queue.pending.delete(entry) => queue.pending.has(entry)
import * as Context from "effect/Context"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as PersistedQueue from "effect/persistence/PersistedQueue"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { build } from "./build.ts"

// The scheduler of `World` never ends the slice of a running fiber. When one ends between the two steps of `take`,
// the memory store loses the element: repros/bugs/distributed-persisted-queue-memory-loses-element.ts

type Status = "absent" | "pending" | "processing" | "completed" | "failed"

const maxAttempts = 2
const world = new World()
const store = Context.get(
  build(world, Layer.buildWithScope(PersistedQueue.layerStoreMemory, Scope.makeUnsafe())),
  PersistedQueue.PersistedQueueStore
)

let state: Status = "absent"
let count = 0
let holders: ReadonlyArray<boolean> = [false, false]
let interrupts = 0
let settle: ((exit: Exit.Exit<void, string>) => void) | undefined = undefined
const fibers: Array<Fiber.Fiber<void, unknown>> = []

const handle = (worker: number) =>
  Effect.scopedWith((scope) =>
    store.take({ name: "jobs", maxAttempts, retryDelay: () => Effect.succeed(Duration.millis(1)) }).pipe(
      Effect.provideService(Scope.Scope, scope),
      // An offer can wake a worker in the same step, which the abstract spec takes as two.
      Effect.tap(Effect.yieldNow),
      Effect.flatMap((item) => {
        state = "processing"
        count = item.attempts
        holders = holders.map((held, index) => held || index === worker)
        return Effect.callback<void, string>((resume) => {
          settle = resume
        }).pipe(
          Effect.onExit((exit) =>
            Effect.sync(() => {
              settle = undefined
              holders = holders.map((held, index) => held && index !== worker)
              if (Exit.isSuccess(exit)) state = "completed"
              else if (Exit.hasInterrupts(exit)) {
                state = "pending"
                count = item.attempts - 1
              } else state = item.attempts >= maxAttempts ? "failed" : "pending"
            })
          )
        )
      })
    )
  )
const worker = (index: number) => Effect.forever(Effect.ignore(handle(index)))

/** @fair */
export const start = () => {
  if (fibers.length < 2) fibers.push(world.fork(worker(fibers.length)))
}

/** @fair */
export const offer = () => {
  if (state !== "absent") return
  state = "pending"
  world.sync(store.offer({ name: "jobs", id: "a", element: "a", isCustomId: true }))
  // An offer of an id that is known changes nothing.
  world.sync(store.offer({ name: "jobs", id: "a", element: "a", isCustomId: true }))
}

/** @fair */
export const succeed = () => {
  settle?.(Exit.void)
}

export const fail = () => {
  settle?.(Exit.fail("no"))
}

export const interrupt = () => {
  if (interrupts > 0 || fibers.length < 2) return
  interrupts++
  fibers[0].interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2 | 3) => {
  world.runTask(index)
}

/** @fair */
export const timer = () => {
  world.runTimer()
}

/** @eventually */
export const ends = () => state === "completed" || state === "failed"

/** @refines ./PersistedQueue.tla */
export const refinesPersistedQueue = () => ({
  status: [state],
  attempts: [count],
  holds: [holders[0] ? 1 : 0, holders[1] ? 1 : 0]
})
