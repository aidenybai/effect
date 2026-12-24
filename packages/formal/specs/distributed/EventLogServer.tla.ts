// @heap 10000
// @timeout 300
// @mutant eventlog/EventLogServerUnencrypted.ts :: entry.remoteSequence > replayedUpTo => true
// @mutant eventlog/EventLogServerUnencrypted.ts :: PubSub.publishAll(pubsub, committed) => PubSub.publish(pubsub, committed[0])
import * as Effect from "effect/Effect"
import * as EventJournal from "effect/eventlog/EventJournal"
import type { StoreId } from "effect/eventlog/EventLogMessage"
import * as EventLogServerUnencrypted from "effect/eventlog/EventLogServerUnencrypted"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { build } from "./build.ts"

// The in-memory store of the server. Two clients write while a third one, which has already seen some entries,
// subscribes to the changes.

const world = new World()
Object.defineProperty(globalThis, "crypto", { value: { getRandomValues: (array: any) => array } })
const storage = build(
  world,
  Effect.provideService(EventLogServerUnencrypted.makeStorageMemory, Scope.Scope, Scope.makeUnsafe())
)
const storeId = "store" as StoreId
const entry = (n: number) => {
  const id = new Uint8Array(16)
  id[15] = n
  return new EventJournal.Entry({
    id: id as EventJournal.EntryId,
    event: "Changed",
    primaryKey: "a",
    payload: new Uint8Array(0)
  })
}
const batches = [[entry(2)], [entry(3), entry(4)]]
build(world, storage.write(storeId, [entry(1)]))

const writers: Array<Fiber.Fiber<unknown, unknown>> = []
const readers: Array<Fiber.Fiber<unknown, unknown>> = []
let start = 0
let received: ReadonlyArray<number> = []

/** @fair */
export const write = () => {
  if (writers.length === 2) return
  writers.push(world.fork(storage.write(storeId, batches[writers.length])))
}

/** @fair */
export const subscribe = (from: 1 | 2 | 3) => {
  if (readers.length === 1) return
  start = from
  readers.push(world.fork(
    Stream.runForEach(
      storage.changes({ storeId, startSequence: from, compactors: new Map() }),
      (change) =>
        Effect.sync(() => {
          received = [...received, change.remoteSequence]
        })
    )
  ))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** The reader gets the entries in the order of the server, none twice and none left out. */
export const inOrder = () => received.every((sequence, index) => sequence === start + index)

/** Both writes succeed. */
export const writesSucceed = () => writers.every((writer) => writer.pollUnsafe()?._tag !== "Failure")

/**
 * The reader gets every entry.
 *
 * @eventually
 */
export const complete = () => readers.length === 1 && received.length === 5 - start
