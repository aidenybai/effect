// `EntityResource` keeps its entity alive while it holds the resource, and its docs say that it releases it "on idle
// timeout or explicit close". Its acquisition calls `Entity.keepAlive(true)` before it adds the finalizer that calls
// `Entity.keepAlive(false)`. When the only caller is interrupted while the keep-alive request is being stored, nothing
// is acquired and the finalizer is never added. The entity then stays in memory for ever, whatever its `maxIdleTime`.
// A `close` of the resource doesn't help, as there is nothing to close.
// Run: node repros/bugs/distributed-entity-resource-keeps-entity.ts (takes 15 seconds)
import * as Entity from "effect/cluster/Entity"
import * as EntityResource from "effect/cluster/EntityResource"
import * as MessageStorage from "effect/cluster/MessageStorage"
import * as RunnerHealth from "effect/cluster/RunnerHealth"
import * as Runners from "effect/cluster/Runners"
import * as RunnerStorage from "effect/cluster/RunnerStorage"
import * as Sharding from "effect/cluster/Sharding"
import * as ShardingConfig from "effect/cluster/ShardingConfig"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Rpc from "effect/rpc/Rpc"

const evicted = new Set<string>()
const User = Entity.make("User", [Rpc.make("Use")])
const UserLayer = User.toLayer(
  Effect.gen(function*() {
    const address = yield* Entity.CurrentAddress
    yield* Effect.addFinalizer(() => Effect.sync(() => evicted.add(address.entityId)))
    const resource = yield* EntityResource.make({ acquire: Effect.void, idleTimeToLive: 10 })
    return { Use: () => Effect.scoped(resource.get) }
  }),
  { maxIdleTime: 1000 }
)
// A store whose commit takes 100 ms to be acknowledged
const slowStorage = Layer.effect(
  MessageStorage.MessageStorage,
  Effect.map(MessageStorage.MessageStorage, (memory) =>
    MessageStorage.MessageStorage.of({
      ...memory,
      saveRequest: (message) => Effect.tap(memory.saveRequest(message), () => Effect.sleep(100))
    }))
).pipe(Layer.provide(MessageStorage.layerMemory))
const layer = UserLayer.pipe(
  Layer.provideMerge(Sharding.layer),
  Layer.provide(Runners.layerNoop),
  Layer.provide([slowStorage, RunnerStorage.layerMemory, RunnerHealth.layerNoop]),
  Layer.provide(ShardingConfig.layer({ shardsPerGroup: 1, entityMessagePollInterval: 200 }))
)
const evictedInTime = await Effect.runPromise(
  Effect.gen(function*() {
    const client = yield* User.client
    yield* client("complete").Use()
    const fiber = yield* Effect.forkChild(client("interrupted").Use(), { startImmediately: true })
    yield* Effect.sleep(50)
    yield* Fiber.interrupt(fiber)
    // The reaper looks every 5 seconds.
    yield* Effect.sleep(15_000)
    return [...evicted]
  }).pipe(Effect.provide(layer), Effect.scoped)
)
for (const id of ["complete", "interrupted"]) {
  const isEvicted = evictedInTime.includes(id)
  console.log(`${isEvicted ? "ok " : "BUG"} the entity of the ${id} call was ${isEvicted ? "" : "not "}evicted`)
}
process.exit(evictedInTime.length === 2 ? 0 : 1)
