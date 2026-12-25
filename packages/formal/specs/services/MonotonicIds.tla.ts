// @mutant internal/ulid.ts :: if (timestamp > lastTimestamp) { => if (timestamp !== lastTimestamp) {
// @mutant internal/ulid.ts :: lastTimestamp = Math.min(lastTimestamp + 1, maxTimestamp) => lastTimestamp = maxTimestamp
// @mutant internal/uuid.ts :: if (timestamp > lastTimestamp) { => if (timestamp !== lastTimestamp) {
// @mutant internal/uuid.ts :: counter++ => counter += 0
import * as SecureRandom from "effect/crypto/SecureRandom"
import { World } from "../../src/World.ts"

type Seed = "zero" | "almostFull" | "full"

/** The last timestamp that fits in 48 bits. */
const end = 2 ** 48 - 1
const start = end - 2
const alphabet = "0123456789ABCDEFGHJKMNPQRSTVWXYZ"

const world = new World()
let seed: Seed = "zero"

const random = SecureRandom.make((size) => {
  const bytes = new Uint8Array(size).fill(seed === "zero" ? 0 : 255)
  if (seed === "almostFull") bytes[size - 1] = 254
  return bytes
})

let ulid = ""
let uuid = ""
let time = -1
let isSorted = true
let isValid = true
let isInTime = true
let generated = 0

/** The number of the last ID in its millisecond, of the 8 in the spec: a random part near its end is near 7. */
const countOf = (id: string) => id === "" ? 0 : alphabet.indexOf(id[25]) % 8

const timeOf = (id: string) => id === "" ? -1 : alphabet.indexOf(id[9]) - alphabet.indexOf("X")

const isEdge = (id: string) => id.slice(10, 25) === "0".repeat(15) || id.slice(10, 25) === "Z".repeat(15)

export const generate = (now: 0 | 1 | 2, next: Seed) => {
  // The order ends at the last timestamp.
  if (generated === 4 || (time === 2 && countOf(ulid) === 7)) return
  generated++
  seed = next
  world.now = start + now
  const nextUlid = world.sync(random.ulid)
  const nextUuid = world.sync(random.uuidV7())
  isSorted = isSorted && nextUlid > ulid && nextUuid > uuid
  isValid = isValid && nextUlid.startsWith("7ZZZZZZZZ") && isEdge(nextUlid) &&
    /^ffffffff-fff[def]-7[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/.test(nextUuid)
  // The spec doesn't tell what the clock said. The timestamp is ahead of it only as far as it has to be.
  isInTime = isInTime && timeOf(nextUlid) === Math.max(now, time + (countOf(ulid) === 7 ? 1 : 0))
  ulid = nextUlid
  uuid = nextUuid
  time = timeOf(ulid)
}

export const sorts = () => isSorted

export const isPunctual = () => isInTime

export const isWellFormed = () => isValid

/** @refines ./MonotonicIdsUlid.tla */
export const spec = () => ({ time, count: countOf(ulid) })
