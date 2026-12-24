// `MessageStorage.clearReplies` promises to "clear replies for the given request id", and `Sharding.reset`
// to "reset the state of a message". The in-memory storage does. `SqlMessageStorage` deletes only the final
// reply (`DELETE ... AND kind = 0`) and keeps the chunks of a streaming request, while it forgets that any
// were sent (`last_reply_id = NULL`). So after a reset:
// - A request with an unacknowledged chunk is never delivered again.
// - A request whose chunks were acknowledged is delivered from the start, and its first chunk then fails on
//   UNIQUE (request_id, sequence).
// Run: node repros/bugs/distributed-sql-reset-keeps-chunks.ts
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
import * as SqlMessageStorage from "effect/cluster/SqlMessageStorage"
import * as Context from "effect/Context"
import * as Digest from "effect/crypto/Digest"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Headers from "effect/http/Headers"
import * as Layer from "effect/Layer"
import * as Option from "effect/Option"
import * as Rpc from "effect/rpc/Rpc"
import * as Schema from "effect/Schema"
// @ts-expect-error the path leads to another project, which only matters when TypeScript emits
import * as SqliteClient from "../../../sql/sqlite-node/src/SqliteClient.ts"

const rpc = Rpc.make("Numbers", { payload: {}, success: Schema.Number, stream: true })
const shardId = ShardId.make("default", 1)

const scenario = Effect.fnUntraced(function*(acknowledge: boolean) {
  const storage = yield* MessageStorage.MessageStorage
  const snowflake = yield* Snowflake.Generator
  const address = EntityAddress.make({
    shardId,
    entityType: EntityType.make("Counter"),
    entityId: EntityId.make("1")
  })
  const requestId = snowflake.nextUnsafe()
  const request = new Message.OutgoingRequest<any>({
    envelope: Envelope.makeRequest<any>({ requestId, address, tag: rpc._tag, payload: {}, headers: Headers.empty }),
    annotations: rpc.annotations,
    context: Context.empty() as any,
    rpc: rpc as any,
    lastReceivedReply: Option.none(),
    respond: () => Effect.void
  })
  const saveReply = (reply: Reply.Reply<any>) =>
    storage.saveReply(new Reply.ReplyWithContext<any>({ reply, context: Context.empty() as any, rpc: rpc as any }))
  const makeChunk = () =>
    new Reply.Chunk<any>({ id: snowflake.nextUnsafe(), requestId, sequence: 0, values: [1] as any })

  yield* storage.saveRequest(request)
  const chunk = makeChunk()
  yield* saveReply(chunk)
  if (acknowledge) {
    yield* storage.saveEnvelope(
      new Message.OutgoingEnvelope({
        envelope: new Envelope.AckChunk({ id: snowflake.nextUnsafe(), address, requestId, replyId: chunk.id }),
        rpc: rpc as any
      })
    )
  }
  yield* saveReply(new Reply.WithExit<any>({ id: snowflake.nextUnsafe(), requestId, exit: Exit.void as any }))

  yield* storage.clearReplies(requestId)

  const replies = yield* storage.repliesForUnfiltered([requestId])
  const delivered = yield* storage.unprocessedMessages([shardId])
  const rerun = yield* Effect.exit(saveReply(makeChunk()))
  return {
    repliesLeft: replies.length,
    isDeliveredAgain: delivered.some((message) => message.envelope._tag === "Request"),
    canReplyAgain: Exit.isSuccess(rerun)
  }
})

const sql = SqlMessageStorage.layer.pipe(
  Layer.provideMerge(Snowflake.layerGenerator),
  Layer.provide([ShardingConfig.layerDefaults, Digest.layerWebCrypto, SqliteClient.layer({ filename: ":memory:" })])
)
const memory = MessageStorage.layerMemory.pipe(
  Layer.provideMerge(Snowflake.layerGenerator),
  Layer.provide(ShardingConfig.layerDefaults)
)

let isBroken = false
for (const [name, layer] of [["memory", memory], ["sql", sql]] as const) {
  for (const acknowledge of [false, true]) {
    const result = await Effect.runPromise(scenario(acknowledge).pipe(Effect.provide(layer as typeof memory)))
    const isOk = result.repliesLeft === 0 && result.isDeliveredAgain && result.canReplyAgain
    console.log(`${isOk ? "ok " : "BUG"} ${name}, chunk ${acknowledge ? "acknowledged" : "pending"}:`, result)
    if (!isOk) isBroken = true
  }
}
process.exit(isBroken ? 1 : 0)
