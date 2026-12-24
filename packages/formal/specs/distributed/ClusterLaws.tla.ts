// @heap 10000
// @mutant cluster/Snowflake.ts :: (snowflake >> constBigInt12) % constBigInt1024 => (snowflake >> constBigInt12) % constBigInt4096
// @mutant cluster/ShardId.ts :: s.lastIndexOf(":") => s.indexOf(":")
// @mutant cluster/internal/shardLock.ts :: Duration.min( => Duration.max(
// @mutant eventlog/EventJournal.ts :: if (sequence === next) next++ => if (sequence >= next) next = sequence + 1
import * as DeliverAt from "effect/cluster/DeliverAt"
import type { MachineId } from "effect/cluster/MachineId"
import * as ShardId from "effect/cluster/ShardId"
import * as Snowflake from "effect/cluster/Snowflake"
import * as DateTime from "effect/DateTime"
import * as Duration from "effect/Duration"
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
// @ts-expect-error the path leads to another project, which only matters when TypeScript emits
import { hashString } from "../../../effect/src/cluster/internal/hash.ts"
// @ts-expect-error the path leads to another project, which only matters when TypeScript emits
import { effectiveInterval } from "../../../effect/src/cluster/internal/shardLock.ts"
// @ts-expect-error the path leads to another project, which only matters when TypeScript emits
import { advanceSequence, nextSequenceAfter } from "../../../effect/src/eventlog/EventJournal.ts"
import { check } from "../../src/World.ts"

type Time = 0 | 1 | 1_000_000_000
type Machine = 0 | 1 | 1023
type Sequence = 0 | 1 | 4095

const snowflake = (time: Time, machine: Machine, sequence: Sequence) =>
  Snowflake.make({
    timestamp: Snowflake.constEpochMillis + time * 999,
    machineId: machine as MachineId,
    sequence
  })

/** The parts of an id can be read back. */
export const snowflakeRoundTrip = (time: Time, machine: Machine, sequence: Sequence) => {
  const parts = Snowflake.toParts(snowflake(time, machine, sequence))
  check(parts.timestamp === Snowflake.constEpochMillis + time * 999, "timestamp")
  check(parts.machineId === machine, "machineId")
  check(parts.sequence === sequence, "sequence")
}

/** Ids are ordered by their time, then by their machine, then by their sequence. */
export const snowflakeOrder = (
  time: Time,
  machine: Machine,
  sequence: Sequence,
  time2: Time,
  machine2: Machine,
  sequence2: Sequence
) => {
  const isBefore = time !== time2 ? time < time2 : machine !== machine2 ? machine < machine2 : sequence < sequence2
  check(snowflake(time, machine, sequence) < snowflake(time2, machine2, sequence2) === isBefore, "order")
}

// ShardId keeps every id it has made, and Hash the hash of every object. Making them here keeps the laws pure.
for (const group of ["", "a", "a:1", ":"]) {
  for (const id of [0, 1, 11, 300]) Hash.hash(ShardId.make(group, id))
}

/** A shard id survives its text form, with a colon in the name of its group too. */
export const shardIdRoundTrip = (group: "" | "a" | "a:1" | ":", id: 0 | 1 | 300) => {
  const shard = ShardId.make(group, id)
  const back = ShardId.fromString(shard.toString())
  check(back.group === group && back.id === id, "round trip")
  check(Equal.equals(shard, back) && Hash.hash(shard) === Hash.hash(back), "equal")
}

/** Different shards of these groups have different texts, so they don't share a lock. */
export const shardIdUnique = (
  group: "" | "a" | "a:1",
  id: 0 | 1 | 11,
  group2: "" | "a" | "a:1",
  id2: 0 | 1 | 11
) => {
  const isSame = group === group2 && id === id2
  check((ShardId.make(group, id).toString() === ShardId.make(group2, id2).toString()) === isSame, "unique")
  // Equal.equals remembers every pair it has compared, which would be a state of its own.
  check(ShardId.make(group, id)[Equal.symbol](ShardId.make(group2, id2)) === isSame, "equal")
}

/** The hash that picks a shard is an integer that doesn't depend on anything but the text. */
export const hashIsAnInteger = (text: "" | "a" | "b" | "ab" | "ba" | "user-1") => {
  const hash = hashString(text)
  check(Number.isSafeInteger(hash) && hash === hashString(text.slice(0, 1) + text.slice(1)), "hash")
}

/** A lock is refreshed as often as configured, and at least three times in its lease. */
export const refreshInterval = (refresh: 1 | 2 | 10 | 40, expiration: 3 | 6 | 35) => {
  const interval = Duration.toMillis(
    effectiveInterval({ shardLockRefreshInterval: refresh, shardLockExpiration: expiration } as any)
  )
  check(interval <= refresh && interval * 3 <= expiration + 1e-5, "short enough")
  check(interval === refresh || Math.abs(interval * 3 - expiration) < 1e-5, "not shorter than needed")
}

/** A message tells its delivery time, or that it has none. */
export const deliverAt = (at: number) => {
  const message = { [DeliverAt.symbol]: () => DateTime.makeUnsafe(at) }
  check(DeliverAt.toMillis(message) === at, "time")
  check(DeliverAt.toMillis({ at }) === null, "none")
}

type Small = 0 | 1 | 2 | 3

/** The cursor of a remote moves past the acknowledged entries, and never past one that wasn't. */
export const cursor = (next: Small, a: Small, b: Small, c: Small) => {
  const acks = [a, b, c].map((sequence) => ({ sequence })) as any
  const after = advanceSequence(next, acks)
  check(after >= next, "never back")
  for (let sequence = next; sequence < after; sequence++) {
    check(sequence === a || sequence === b || sequence === c, "no hole")
  }
  check(after !== a && after !== b && after !== c, "as far as it goes")
}

/** After a delivery the cursor is past every delivered entry, and never moves back. */
export const cursorAfterDelivery = (next: Small, a: Small, b: Small) => {
  const after = nextSequenceAfter([{ remoteSequence: a }, { remoteSequence: b }] as any, next)
  check(after === Math.max(next, a + 1, b + 1), "maximum")
}
