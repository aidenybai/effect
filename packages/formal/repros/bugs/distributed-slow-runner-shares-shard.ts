// A singleton "should have one active owner in an Effect cluster" (docs of `cluster/Singleton`), and
// `shardLockRefreshInterval` is cut to a third of `shardLockExpiration` "to preserve enough time to stop entities
// safely". That leaves out the acquisition. The storage takes the lock, and then `acquire` and `resetShards` may each
// use a whole interval before the shard counts as acquired. The next refresh starts up to one interval later and may
// use another one. So a runner that no operation of its own has timed out on uses a lock for up to 4/3 of the
// expiration (40 seconds of 35 with the defaults), and another runner takes the expired lock meanwhile.
//
// Here runner A has a slow connection: each lock operation takes 1.9 of the 2 seconds it is allowed. B joins, is
// assigned some shards of A, and runs their singletons while A still does.
// Run: node repros/bugs/distributed-slow-runner-shares-shard.ts (takes about 9 seconds)
import * as MessageStorage from "effect/cluster/MessageStorage"
import * as RunnerAddress from "effect/cluster/RunnerAddress"
import * as RunnerHealth from "effect/cluster/RunnerHealth"
import * as Runners from "effect/cluster/Runners"
import * as RunnerStorage from "effect/cluster/RunnerStorage"
import * as Sharding from "effect/cluster/Sharding"
import * as ShardingConfig from "effect/cluster/ShardingConfig"
import * as Singleton from "effect/cluster/Singleton"
import * as Snowflake from "effect/cluster/Snowflake"
import * as SqlRunnerStorage from "effect/cluster/SqlRunnerStorage"
import * as Effect from "effect/Effect"
import * as Layer from "effect/Layer"
import * as Option from "effect/Option"
// @ts-expect-error the path leads to another project, which only matters when TypeScript emits
import * as SqliteClient from "../../../sql/sqlite-node/src/SqliteClient.ts"

const expiration = 6_000
const latency = 1_900
const start = Date.now()
const running = new Map<string, Set<string>>()
let shared = 0

const singleton = (runner: string, name: string) =>
  Singleton.make(
    name,
    Effect.acquireUseRelease(
      Effect.sync(() => {
        const owners = running.get(name) ?? new Set<string>()
        running.set(name, owners.add(runner))
        if (owners.size === 2) {
          shared++
          console.log(`BUG ${name} runs on both runners after ${Date.now() - start} ms`)
        }
      }),
      () => Effect.never,
      () =>
        Effect.sync(() => {
          running.get(name)?.delete(runner)
        })
    )
  )

const runner = (name: string, port: number, delay: number) => {
  const config = ShardingConfig.layer({
    runnerAddress: Option.some(RunnerAddress.make("localhost", port)),
    shardsPerGroup: 20,
    shardLockExpiration: expiration,
    refreshAssignmentsInterval: 4_000
  })
  const storage = Layer.effect(
    RunnerStorage.RunnerStorage,
    Effect.map(RunnerStorage.RunnerStorage, (storage) =>
      RunnerStorage.RunnerStorage.of({
        ...storage,
        // The answer of `acquire` and the request of `refresh` are what is slow.
        acquire: (address, shards) => Effect.tap(storage.acquire(address, shards), Effect.sleep(delay)),
        refresh: (address, shards) => Effect.delay(storage.refresh(address, shards), delay),
        getRunners: Effect.delay(storage.getRunners, delay / 5)
      }))
  ).pipe(Layer.provide(SqlRunnerStorage.layer))
  const messages = Layer.effect(
    MessageStorage.MessageStorage,
    Effect.map(MessageStorage.MessageStorage, (storage) =>
      MessageStorage.MessageStorage.of({
        ...storage,
        resetShards: (shards) => Effect.delay(storage.resetShards(shards), delay)
      }))
  ).pipe(Layer.provide(MessageStorage.layerMemory))
  return Layer.mergeAll(
    singleton(name, "singleton 0"),
    ...Array.from({ length: 9 }, (_, index) => singleton(name, `singleton ${index + 1}`))
  )
    .pipe(
      Layer.provide(Sharding.layer),
      Layer.provide([storage, RunnerHealth.layerNoop, Runners.layerNoop]),
      Layer.provide([messages, Snowflake.layerGenerator]),
      Layer.provide(config)
    )
}

await Effect.runPromise(
  Effect.gen(function*() {
    yield* Effect.forkScoped(Layer.launch(runner("A", 1, latency)))
    yield* Effect.sleep(7_500)
    yield* Effect.forkScoped(Layer.launch(runner("B", 2, 0)))
    yield* Effect.sleep(1_500)
  }).pipe(Effect.scoped, Effect.provide(SqliteClient.layer({ filename: ":memory:" })), Effect.timeout(30_000))
)
if (shared === 0) console.log("ok  every singleton ran on one runner at a time")
process.exit(shared === 0 ? 0 : 1)
