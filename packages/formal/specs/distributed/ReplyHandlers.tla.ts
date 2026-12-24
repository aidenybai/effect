// @heap 10000
// @mutant cluster/MessageStorage.ts :: handler.resume(Effect.void) => if (i === 0) handler.resume(Effect.void)
// @mutant cluster/MessageStorage.ts :: return handlers.length === 1 => return handlers.length > 0
// @mutant cluster/MessageStorage.ts :: if (handlers.length === 0 && replyHandlers.get(requestId) === handlers) { => if (replyHandlers.get(requestId) === handlers) {
import * as EntityAddress from "effect/cluster/EntityAddress"
import * as EntityId from "effect/cluster/EntityId"
import * as EntityType from "effect/cluster/EntityType"
import * as MessageStorage from "effect/cluster/MessageStorage"
import * as ShardId from "effect/cluster/ShardId"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"
import { build } from "./build.ts"

// Two callers on one runner wait for the replies of the same request.

const world = new World()
const address = EntityAddress.make({
  shardId: ShardId.make("default", 1),
  entityType: EntityType.make("Counter"),
  entityId: EntityId.make("1")
})
const storage = build(
  world,
  MessageStorage.make({
    saveReply: (reply: unknown) => Effect.succeed(reply),
    withTransaction: (effect: unknown) => effect
  } as any)
)

interface Caller {
  readonly from: number
  readonly fiber: Fiber.Fiber<void, unknown>
}

let saved = 0
let hasExit = false
let isMoved = false
let interrupted = -1
let seen: ReadonlyArray<ReadonlyArray<number>> = [[], []]
const callers: Array<Caller> = []
const saves: Array<Fiber.Fiber<unknown, unknown>> = []

const isSaving = () => saves.some((save) => save.pollUnsafe() === undefined)

/** @fair */
export const wait = () => {
  if (callers.length === 2 || hasExit || isMoved || isSaving()) return
  const index = callers.length
  callers.push({
    from: saved,
    fiber: world.fork(storage.registerReplyHandler({
      _tag: "OutgoingRequest",
      envelope: { requestId: 1, address },
      respond: (reply: { readonly sequence: number }) =>
        Effect.andThen(
          Effect.yieldNow,
          Effect.sync(() => {
            seen = seen.map((numbers, other) => other === index ? [...numbers, reply.sequence] : numbers)
          })
        )
    } as any))
  })
}

const saveReply = (reply: object) => world.fork(storage.saveReply({ reply: { ...reply, requestId: 1 } } as any))

/** The caller acknowledges a chunk before the next one is saved. */
export const saveChunk = () => {
  if (saved === 2 || hasExit || isSaving()) return
  saves.push(saveReply({ _tag: "Chunk", sequence: saved++ }))
}

/** @fair */
export const saveExit = () => {
  if (hasExit || isSaving() || callers.length < 2) return
  hasExit = true
  saves.push(saveReply({ _tag: "WithExit", sequence: 9 }))
}

/** The shard moves to another runner while the callers wait. */
export const move = () => {
  if (isMoved || hasExit || isSaving()) return
  isMoved = true
  world.fork(storage.unregisterShardReplyHandlers(address.shardId))
}

/**
 * An interrupted caller stops waiting. Not while a reply is handed out: then the other caller can miss the reply, see
 * repros/bugs/distributed-message-storage-handler-skipped.ts
 */
export const interrupt = (index: 0 | 1) => {
  if (interrupted !== -1 || index >= callers.length || hasExit || isMoved || isSaving()) return
  interrupted = index
  callers[index].fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

const expected = (caller: Caller) => {
  const numbers: Array<number> = []
  for (let sequence = caller.from; sequence < saved; sequence++) numbers.push(sequence)
  return hasExit ? [...numbers, 9] : numbers
}

/** A caller sees every reply saved after it registered, once and in order. */
export const seesEveryReply = () =>
  isSaving() || isMoved ||
  callers.every((caller, index) => index === interrupted || String(seen[index]) === String(expected(caller)))

/** A caller waits until the exit is saved or the shard moves. It is told which. */
export const waitsForExit = () =>
  callers.every(({ fiber }, index) => {
    const exit = fiber.pollUnsafe()
    if (exit === undefined || index === interrupted) return true
    return Exit.isSuccess(exit) ? hasExit : isMoved
  })

/** @eventually */
export const ends = () =>
  callers.length === 2 && callers.every(({ fiber }) => fiber.pollUnsafe() !== undefined) || isMoved

/** No caller waits on a runner that lost the shard. */
export const wakesAfterMove = () =>
  !isMoved || world.tasks.length > 0 || callers.every(({ fiber }) => fiber.pollUnsafe() !== undefined)
