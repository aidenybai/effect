// @heap 10000
// @mutant eventlog/EventJournal.ts :: if (byId.has(idString)) { => if (false) {
// @mutant eventlog/EventJournal.ts :: const uploaded = new Set(entries) => const uploaded = new Set(ensureRemote(remoteId).missing)
// @mutant eventlog/EventJournal.ts :: while (i > 0 && Entry.Order(journal[i - 1], oldest) > 0) i-- => while (i > 1 && Entry.Order(journal[i - 2], oldest) > 0) i--
import * as Effect from "effect/Effect"
import * as EventJournal from "effect/eventlog/EventJournal"
import { check, World } from "../../src/World.ts"
import { build } from "./build.ts"

// One device writes entries, imports those of the server A and uploads to the server B, all at the same time.

const world = new World()
Date.now = () => world.now
Object.defineProperty(globalThis, "crypto", { value: { getRandomValues: (array: any) => array } })

const journal = build(world, EventJournal.makeMemory)
const lock = journal.withLock("store" as any)
const serverId = (byte: number) => new Uint8Array(16).fill(byte) as EventJournal.RemoteId
const A = serverId(1)
const B = serverId(2)
const makeEntry = (millis: number, primaryKey: string) => {
  const id = new Uint8Array(16)
  id[5] = millis
  return new EventJournal.Entry({
    id: id as EventJournal.EntryId,
    event: "Set",
    primaryKey,
    payload: new Uint8Array()
  }, { disableChecks: true })
}
// The first remote entry is older than every local one, the second newer.
const remote = [makeEntry(1, "a"), makeEntry(200, "a")]
const remoteEntry = (index: number) =>
  new EventJournal.RemoteEntry({ remoteSequence: index, entry: remote[index] }, { disableChecks: true })
world.now = 100

const isRemote = (entry: EventJournal.Entry) => remote.includes(entry)
const after = (left: EventJournal.Entry, right: EventJournal.Entry) => EventJournal.Entry.Order(left, right) > 0

let committed: ReadonlyArray<EventJournal.Entry> = []
let uploaded: ReadonlyArray<EventJournal.Entry> = []
let limits = { writes: 0, imports: 0, uploads: 0 }
let writes = 0
let imports = 0
let uploads = 0
let failures = 0
let sequence = 0
let isRead = false

// A throw inside a fiber would only end that fiber.
let broken = ""
const expect = (condition: boolean, message: string) => {
  if (!condition) broken = message
}
export const promisesHold = () => broken === ""

const settle = (isOk: boolean) => Effect.andThen(Effect.yieldNow, isOk ? Effect.void : Effect.fail("no"))

/** Two of the three kinds of work at a time keep the number of schedules small. */
export const choose = (next: "import" | "upload" | "all") => {
  if (limits.writes > 0) return
  limits = next === "import"
    ? { writes: 1, imports: 2, uploads: 0 }
    : next === "upload"
    ? { writes: 2, imports: 0, uploads: 2 }
    : { writes: 1, imports: 1, uploads: 1 }
}

const canStart = (count: number, limit: number, isOk: boolean) => {
  if (count === limit || !isOk && failures === 1) return false
  if (!isOk) failures++
  return true
}

/** A handler of the event may fail, and then nothing is written. */
export const write = (isOk: boolean) => {
  if (!canStart(writes, limits.writes, isOk)) return
  writes++
  world.fork(
    lock(journal.write({
      event: "Set",
      primaryKey: "a",
      payload: new Uint8Array(),
      effect: (entry) => Effect.as(settle(isOk), entry)
    })).pipe(Effect.map((entry) => {
      committed = [...committed, entry]
    }))
  )
}

/** The server A sends its entries from the sequence that the device asks for, or some of them again. */
export const receive = (from: 0 | 1, to: 1 | 2, isOk: boolean) => {
  if (from >= to || from > sequence || !canStart(imports, limits.imports, isOk)) return
  imports++
  const entries = from === 0 && to === 2 ? [remoteEntry(0), remoteEntry(1)] : [remoteEntry(from)]
  world.fork(lock(Effect.flatMap(
    Effect.suspend(() => {
      const before = committed
      return journal.writeFromRemote({
        remoteId: A,
        entries,
        effect: (batch) => {
          batch.forEach(({ conflicts, entry }) => {
            const expected = before.filter((other) => after(other, entry))
            expect(!before.includes(entry), "an entry is applied once")
            expect(
              conflicts.length === expected.length && expected.every((other) => conflicts.includes(other)),
              "the conflicts of an entry are the newer entries of its key"
            )
          })
          return settle(isOk) as Effect.Effect<void, any>
        }
      })
    }),
    () =>
      Effect.sync(() => {
        committed = [...committed, ...entries.map((_) => _.entry).filter((entry) => !committed.includes(entry))]
        sequence = Math.max(sequence, to)
      })
  )))
}

/** An upload to B may fail, and entries may be written while it runs. */
export const upload = (isOk: boolean) => {
  if (!canStart(uploads, limits.uploads, isOk)) return
  uploads++
  world.fork(journal.withRemoteUncommited(B, (entries) =>
    Effect.map(settle(isOk), () => {
      expect(entries.every((entry) => !uploaded.includes(entry)) || uploads > 1, "an entry is uploaded once")
      uploaded = [...uploaded, ...entries.filter((entry) => !uploaded.includes(entry))]
    })))
}

export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** When all is quiet, the journal has exactly the committed entries, once each and in order. */
export const read = () => {
  if (isRead || limits.writes === 0 || world.tasks.length > 0) return
  if (writes < limits.writes || imports < limits.imports || uploads < limits.uploads) return
  isRead = true
  const entries = world.sync(journal.entries)
  check(entries.length === committed.length, "no entry is lost or duplicated")
  check(entries.every((entry) => committed.includes(entry)), "only committed entries are stored")
  check(world.sync(journal.nextRemoteSequence(A)) === sequence, "the next sequence follows the imported entries")
  let missing: ReadonlyArray<EventJournal.Entry> = []
  world.sync(journal.withRemoteUncommited(B, (entries) =>
    Effect.sync(() => {
      missing = entries
    })))
  check(
    committed.every((entry) => uploaded.includes(entry) || missing.includes(entry)),
    "an entry waits for B until it is uploaded"
  )
  world.sync(
    journal.withRemoteUncommited(A, (entries) =>
      Effect.sync(() =>
        check(
          entries.every((entry) => !isRemote(entry)),
          "A doesn't get its own entries back"
        )
      ))
  )
}
