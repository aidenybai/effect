// `node repros/bugs/distributed-late-request-hangs-at-capacity.ts`
//
// The docs of `Runners.make` promise "duplicate requests are resumed from stored replies when possible", and
// `Runners.send` falls back to the stored reply when the runner says it can't serve the request. A runner reads
// requests from storage too, so it may have finished one before the RPC for it arrives. Then the runner answers
// `EntityNotAssignedToRunner` and the caller reads the reply from storage.
//
// A runner with `maxResidentEntities` entities doesn't answer at all. Its storage loop takes a request that the read
// didn't return for one that is still waiting for a free slot, and reports success. The handler of the RPC goes on
// waiting for a reply that was saved before it began to listen, so the caller hangs although the reply is in storage.
import * as ClusterSchema from "effect/cluster/ClusterSchema"
import * as Entity from "effect/cluster/Entity"
import * as EntityAddress from "effect/cluster/EntityAddress"
import * as EntityId from "effect/cluster/EntityId"
import * as EntityType from "effect/cluster/EntityType"
import * as Envelope from "effect/cluster/Envelope"
import * as Message from "effect/cluster/Message"
import * as MessageStorage from "effect/cluster/MessageStorage"
import * as RunnerHealth from "effect/cluster/RunnerHealth"
import * as Runners from "effect/cluster/Runners"
import * as RunnerServer from "effect/cluster/RunnerServer"
import * as RunnerStorage from "effect/cluster/RunnerStorage"
import * as Sharding from "effect/cluster/Sharding"
import * as ShardingConfig from "effect/cluster/ShardingConfig"
import * as Snowflake from "effect/cluster/Snowflake"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Headers from "effect/http/Headers"
import * as Layer from "effect/Layer"
import * as Option from "effect/Option"
import * as Queue from "effect/Queue"
import * as Rpc from "effect/rpc/Rpc"
import type * as RpcSerialization from "effect/rpc/RpcSerialization"
import * as RpcServer from "effect/rpc/RpcServer"
import * as RpcTest from "effect/rpc/RpcTest"
import * as Schema from "effect/Schema"

const codecFor = Schema.toCodecJson as RpcSerialization.CodecFor
const add = Rpc.make("Add", { payload: { by: Schema.Number }, success: Schema.Number })
  .annotate(ClusterSchema.Persisted, true)
const Counter = Entity.make("Counter", [add])

const protocol = Layer.effect(
  RpcServer.Protocol,
  Effect.map(Queue.unbounded<number>(), (disconnects) =>
    RpcServer.Protocol.of({
      run: () => Effect.never,
      disconnects,
      send: () => Effect.void,
      end: () => Effect.void,
      clientIds: Effect.succeed(new Set()),
      initialMessage: Effect.succeedNone,
      supportsAck: false,
      supportsTransferables: false,
      supportsSpanPropagation: false,
      supportsNotifications: false,
      codecFor
    }))
)

const runner = (maxResidentEntities: number) =>
  RunnerServer.layerHandlers.pipe(
    Layer.provide(protocol),
    Layer.provideMerge(Counter.toLayer({ Add: ({ payload }) => Effect.succeed(payload.by + 1) })),
    Layer.provideMerge(Sharding.layer),
    Layer.provideMerge(Snowflake.layerGenerator),
    Layer.provide([RunnerStorage.layerMemory, RunnerHealth.layerNoop, Runners.layerNoop]),
    Layer.provideMerge(MessageStorage.layerMemory),
    Layer.provide(ShardingConfig.layer({ maxResidentEntities, entityMessagePollInterval: 200 }))
  )

const scenario = Effect.fnUntraced(function*() {
  const sharding = yield* Sharding.Sharding
  const storage = yield* MessageStorage.MessageStorage
  const snowflake = yield* Snowflake.Generator
  const runnerClient = yield* RpcTest.makeClient(Runners.Rpcs)
  yield* Effect.sleep(200)

  // What `Runners` does for a persisted request: save it, then send it to the runner.
  const id = EntityId.make("1")
  const message = new Message.OutgoingRequest<any>({
    envelope: Envelope.makeRequest<any>({
      requestId: snowflake.nextUnsafe(),
      address: EntityAddress.make({
        shardId: sharding.getShardId(id, "default"),
        entityType: EntityType.make("Counter"),
        entityId: id
      }),
      tag: "Add",
      payload: { by: 1 },
      headers: Headers.empty
    }),
    annotations: add.annotations,
    context: Context.empty() as any,
    rpc: add as any,
    lastReceivedReply: Option.none(),
    respond: () => Effect.void
  })
  yield* storage.saveRequest(message)
  // The network is slow. Meanwhile the runner polls the storage and runs the request.
  yield* Effect.sleep(1_000)
  const stored = yield* storage.repliesForUnfiltered([message.envelope.requestId])
  const request = yield* Message.serializeRequest(message, codecFor)
  const answer = yield* runnerClient.Effect({ request, persisted: true }).pipe(
    Effect.match({ onFailure: (error) => error._tag, onSuccess: (reply) => reply._tag }),
    Effect.timeoutOption(5_000)
  )
  return { stored: stored.length, answer: Option.getOrElse(answer, () => "none in 5 seconds") }
}, Effect.scoped)

const run = (max: number) => Effect.runPromise(Effect.provide(scenario(), runner(max)) as Effect.Effect<any>)
const below = await run(2)
const full = await run(1)
console.log(`below the capacity: ${below.stored} stored reply, the runner answers ${below.answer}`)
console.log(`at the capacity:    ${full.stored} stored reply, the runner answers ${full.answer}`)
if (full.answer.startsWith("none")) {
  console.log("BUG: the caller of a finished request hangs when the runner is full")
  process.exit(1)
}
console.log("ok")
process.exit(0)
