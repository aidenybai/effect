// The docs of `MessageStorage.registerReplyHandler` say that callers "rely on it to see every reply saved after
// that point". When two callers wait for the same request, `saveReply` runs their handlers with `Effect.forEach`
// over the live array of handlers, and an interrupted caller removes itself with `handlers.splice`. So when the
// first caller is interrupted while its `respond` is suspended, the second one moves to index 0 and is skipped:
// it never sees the chunk.
// Run: node repros/bugs/distributed-message-storage-handler-skipped.ts
import * as EntityAddress from "effect/cluster/EntityAddress"
import * as EntityId from "effect/cluster/EntityId"
import * as EntityType from "effect/cluster/EntityType"
import * as Envelope from "effect/cluster/Envelope"
import * as Message from "effect/cluster/Message"
import * as MessageStorage from "effect/cluster/MessageStorage"
import * as Reply from "effect/cluster/Reply"
import * as ShardId from "effect/cluster/ShardId"
import * as ShardingConfig from "effect/cluster/ShardingConfig"
import * as Snowflake from "effect/cluster/Snowflake"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Headers from "effect/http/Headers"
import * as Layer from "effect/Layer"
import * as Option from "effect/Option"
import * as Rpc from "effect/rpc/Rpc"
import * as Schema from "effect/Schema"

const rpc = Rpc.make("Numbers", { payload: {}, success: Schema.Number, stream: true })

const scenario = (isInterrupted: boolean) =>
  Effect.gen(function*() {
    const storage = yield* MessageStorage.MessageStorage
    const snowflake = yield* Snowflake.Generator
    const requestId = snowflake.nextUnsafe()
    const address = EntityAddress.make({
      shardId: ShardId.make("default", 1),
      entityType: EntityType.make("Counter"),
      entityId: EntityId.make("1")
    })
    const makeRequest = (respond: Effect.Effect<void>) =>
      new Message.OutgoingRequest<any>({
        envelope: Envelope.makeRequest<any>({ requestId, address, tag: rpc._tag, payload: {}, headers: Headers.empty }),
        annotations: rpc.annotations,
        context: Context.empty() as any,
        rpc: rpc as any,
        lastReceivedReply: Option.none(),
        respond: () => respond
      })
    let seen = 0
    const slow = makeRequest(Effect.sleep(20))
    const second = makeRequest(Effect.sync(() => {
      seen++
    }))
    yield* storage.saveRequest(slow)
    const first = yield* Effect.forkChild(storage.registerReplyHandler(slow), { startImmediately: true })
    yield* Effect.forkChild(storage.registerReplyHandler(second), { startImmediately: true })

    const save = yield* Effect.forkChild(
      storage.saveReply(
        new Reply.ReplyWithContext<any>({
          reply: new Reply.Chunk<any>({ id: snowflake.nextUnsafe(), requestId, sequence: 0, values: [1] }),
          context: Context.empty() as any,
          rpc: rpc as any
        })
      ),
      { startImmediately: true }
    )
    if (isInterrupted) yield* Fiber.interrupt(first)
    yield* Fiber.join(save)
    return seen
  })

const layer = MessageStorage.layerMemory.pipe(
  Layer.provideMerge(Snowflake.layerGenerator),
  Layer.provide(ShardingConfig.layerDefaults)
)
let isBroken = false
for (const isInterrupted of [false, true]) {
  const seen = await Effect.runPromise(scenario(isInterrupted).pipe(Effect.provide(layer)))
  console.log(
    `${seen === 1 ? "ok " : "BUG"} first caller ${
      isInterrupted ? "interrupted" : "waits"
    }: second saw ${seen} of 1 chunks`
  )
  if (seen !== 1) isBroken = true
}
process.exit(isBroken ? 1 : 0)
