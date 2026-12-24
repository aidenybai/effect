// @heap 10000
// @mutant cluster/MessageStorage.ts :: if (claimedAt !== undefined && claimedAt > now - claimExpirationMillis) { => if (claimedAt !== undefined) {
// @mutant cluster/MessageStorage.ts :: if (reply._tag === "Chunk" && reply.sequence <= sequence) { => if (reply._tag === "Chunk" && reply.sequence < sequence) {
// @mutant cluster/MessageStorage.ts :: ? requestsByPrimaryKey.get(primaryKey) => ? undefined
// @mutant cluster/MessageStorage.ts :: if (deleted.has(entry.envelope.requestId)) requestsByPrimaryKey.delete(primaryKey) => if (false) requestsByPrimaryKey.delete(primaryKey)
import type * as Envelope from "effect/cluster/Envelope"
import * as MessageStorage from "effect/cluster/MessageStorage"
import * as Snowflake from "effect/cluster/Snowflake"
import * as Effect from "effect/Effect"
import * as Option from "effect/Option"
import { check, World } from "../../src/World.ts"
import { build } from "./build.ts"

const world = new World()
// The generator picks a random machine id.
Math.random = () => 0.5
const generator = build(world, Snowflake.makeGenerator)
const { encoded } = build(
  world,
  MessageStorage.MemoryDriver.make.pipe(Effect.provideService(Snowflake.Generator, generator))
)

// Every fiber takes a fresh id, so a fiber per operation would never bring a state back. One fiber runs them all.
let submit: (effect: Effect.Effect<void>) => void = () => {}
const serve: Effect.Effect<never> = Effect.flatMap(
  Effect.callback<void>((resume) => {
    submit = resume
  }),
  () => serve
)
world.fork(serve)
const run = <A>(effect: Effect.Effect<A, unknown>): A => {
  let result: A | undefined = undefined
  submit(Effect.map(Effect.orDie(effect), (value) => {
    result = value
  }))
  return result as A
}

const shard = "default:1"
const claimMillis = 10 * 60 * 1000
const requestEnvelope = (id: number): Envelope.Encoded => ({
  _tag: "Request",
  requestId: String(id),
  address: { shardId: { group: "default", id: 1 }, entityType: "Counter", entityId: "1" },
  tag: "Numbers",
  payload: {},
  headers: {}
} as any)

// What the storage has promised so far. `claimedAt` is the time of the claim that a runner holds, or -1.
let stored = 0
let claimedAt = -1
let now = 0
let chunks = 0
let acked = 0
let hasExit = false
let rounds = 0
let nextReply = 10
let lastReply = ""

const isFree = () => claimedAt === -1 || claimedAt <= now - claimMillis

/** Two callers send a request with the same primary key. The first one wins, and the second is told so. */
export const save = (id: 1 | 2) => {
  const result = run(encoded.saveEnvelope({ envelope: requestEnvelope(id), primaryKey: "key", deliverAt: null }))
  if (stored === 0) {
    check(result._tag === "Success", "the first request of a key is stored")
    stored = id
    return
  }
  if (result._tag !== "Duplicate") throw new Error("a second request of a key is a duplicate")
  check(String(result.originalId) === String(stored), "a duplicate learns the id of the first request")
  check(!hasExit || chunks > 0 || Option.isSome(result.lastReceivedReply), "a duplicate gets the exit at once")
}

/** A runner of the shard reads its messages. */
export const claim = () => {
  const messages = run(encoded.unprocessedMessages([shard], now, { limit: 1 }))
  const isDue = stored !== 0 && !hasExit && isFree()
  check(messages.length === (isDue ? 1 : 0), "a request is read when it has no exit and no live claim, else not")
  if (!isDue) return
  check(messages[0].envelope.requestId === String(stored), "the stored request is read")
  check(Option.isSome(messages[0].lastSentReply) === (chunks > 0), "a new runner continues after the last chunk")
  claimedAt = now
}

export const readOther = () =>
  check(run(encoded.unprocessedMessages(["default:2"], now, {})).length === 0, "a runner reads only its shards")

const save_ = (reply: object) => {
  lastReply = String(nextReply++)
  return run(encoded.saveReply({ ...reply, id: lastReply, requestId: String(stored) } as any))
}

/** The runner of a claimed request sends a chunk once the caller has received the one before. */
export const chunk = () => {
  if (claimedAt === -1 || hasExit || chunks === 2 || acked < chunks) return
  save_({ _tag: "Chunk", sequence: chunks, values: [chunks] })
  chunks++
}

export const ack = () => {
  if (acked === chunks) return
  run(encoded.saveEnvelope({
    envelope: {
      _tag: "AckChunk",
      id: String(100 + acked),
      requestId: String(stored),
      replyId: lastReply,
      address: { shardId: { group: "default", id: 1 }, entityType: "Counter", entityId: "1" }
    } as any,
    primaryKey: null,
    deliverAt: null
  }))
  acked = chunks
  // The runner of the shard takes the acknowledgement, only once, and with it the request if that is free.
  const read = () => run(encoded.unprocessedMessages([shard], now, {})).filter((_) => _.envelope._tag === "AckChunk")
  const first = read().length
  check(first === 1 && read().length === 0, "an acknowledgement is read once")
  if (!hasExit && isFree()) claimedAt = now
}

export const exit = () => {
  if (claimedAt === -1 || hasExit || acked < chunks) return
  save_({ _tag: "WithExit", exit: { _tag: "Success", value: null } })
  hasExit = true
  claimedAt = -1
}

/** A workflow engine runs the request again, but only if the reply is still the one it has seen. */
export const reset = (isStale: boolean) => {
  if (!hasExit || rounds === 1) return
  run(encoded.clearReplies(BigInt(stored) as any, { expectedReplyId: BigInt(isStale ? 1 : lastReply) as any }))
  if (isStale) return
  rounds++
  hasExit = false
  chunks = 0
  acked = 0
}

/** The shard moves to another runner, which reads the requests of the last one again. */
export const move = () => {
  run(encoded.resetShards([shard]))
  claimedAt = -1
}

export const tick = () => {
  if (now < claimMillis) now += claimMillis
}

/** Retention deletes only requests with an exit, and frees their primary key. */
export const prune = () => {
  if (rounds === 1 || stored === 0) return
  const count = run(encoded.deleteProcessed({
    completedBefore: Number.MAX_SAFE_INTEGER,
    entityType: "Counter" as any,
    limit: 10
  } as any))
  check(count === (hasExit ? 1 : 0), "exactly the finished requests are deleted")
  if (!hasExit) return
  rounds++
  stored = 0
  chunks = 0
  acked = 0
  hasExit = false
}

/** The caller reads what it hasn't acknowledged, in order and without a gap, and the exit last. */
export const read = () => {
  if (stored === 0) return
  const replies = run(encoded.repliesFor([String(stored)]))
  check(replies.length === chunks - acked + (hasExit ? 1 : 0), "nothing is missing and nothing comes twice")
  replies.forEach((reply, index) =>
    check(
      reply._tag === "Chunk" ? reply.sequence === acked + index : hasExit && index === replies.length - 1,
      "the replies come in order"
    )
  )
}
