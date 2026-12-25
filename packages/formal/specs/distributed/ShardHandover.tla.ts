// @heap 10000
// @timeout 300
// @mutant cluster/Sharding.ts :: yield* storage.resetShards(acquired).pipe( => yield* Effect.succeed(acquired).pipe(
// @mutant cluster/Sharding.ts :: if (!shardLocksHealthyLatch.closeUnsafe()) return Effect.void => if (shardLocksHealthyLatch.closeUnsafe()) return Effect.void
import * as ClusterSchema from "effect/cluster/ClusterSchema"
import * as Entity from "effect/cluster/Entity"
import * as MachineId from "effect/cluster/MachineId"
import * as MessageStorage from "effect/cluster/MessageStorage"
import type { Runner } from "effect/cluster/Runner"
import * as RunnerAddress from "effect/cluster/RunnerAddress"
import * as RunnerHealth from "effect/cluster/RunnerHealth"
import * as Runners from "effect/cluster/Runners"
import * as RunnerStorage from "effect/cluster/RunnerStorage"
import type { ShardId } from "effect/cluster/ShardId"
import * as Sharding from "effect/cluster/Sharding"
import * as ShardingConfig from "effect/cluster/ShardingConfig"
import * as Effect from "effect/Effect"
import * as Layer from "effect/Layer"
import * as Logger from "effect/Logger"
import * as Option from "effect/Option"
import * as Rpc from "effect/rpc/Rpc"
import * as Schema from "effect/Schema"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { build } from "./build.ts"

// Two runners share one shard, on one clock. The lock storage below has the rules of SqlRunnerStorage: a lock is free
// once it has expired, and only its owner refreshes or releases it. One runner can lose its connection to that storage
// at any moment. Its calls then never return, while its fibers and its connection to the message storage go on.
//
// A slow answer of the lock storage, instead of none, lets two runners use the shard:
// repros/bugs/distributed-slow-runner-shares-shard.ts

const interval = 1000
const expiration = 3 * interval
const horizon = 8 * interval

const world = new World()
// interruptShard spins from the opening of the latch `closed` to the removal of its entry, until its budget is used up.
Object.assign(world.scheduler, {
  shouldYield: (fiber: { readonly currentOpCount: number }) => fiber.currentOpCount >= 2048
})
Math.random = () => 0.5
const lock = { owner: "", expires: 0 }
const registered: Array<Runner> = []
let lost = ""
let live: ReadonlyArray<string> = []
let handled = 0

const storageOf = (self: string) => {
  const call = <A>(f: () => A) => Effect.suspend(() => lost === self ? Effect.never : Effect.sync(f))
  const free = () => {
    if (lock.owner === self) lock.owner = ""
  }
  return RunnerStorage.RunnerStorage.of({
    // The health check has seen the loss at once, the worst case for a takeover.
    getRunners: call(() => registered.map((runner) => [runner, runner.address.host !== lost])),
    register: (runner) =>
      Effect.sync(() => {
        registered.push(runner)
        return MachineId.make(registered.length)
      }),
    unregister: () => Effect.void,
    setRunnerHealth: () => Effect.void,
    acquire: (_, ids) =>
      call(() => {
        const wanted: Array<ShardId> = Array.from(ids)
        if (wanted.length === 0) return wanted
        if (lock.owner !== self && lock.owner !== "" && lock.expires > world.now) return []
        lock.owner = self
        lock.expires = world.now + expiration
        return wanted
      }),
    refresh: (_, ids) =>
      call(() => {
        const held: Array<ShardId> = Array.from(ids)
        if (held.length === 0 || lock.owner !== self) return []
        lock.expires = world.now + expiration
        return held
      }),
    release: () => call(free),
    releaseAll: () => call(free)
  })
}

const Job = Entity.make("Job", [
  Rpc.make("Run", {
    payload: { id: Schema.String },
    primaryKey: (payload) => payload.id,
    success: Schema.Number
  }).annotate(ClusterSchema.Persisted, true)
])
const messages = build(
  world,
  Layer.buildWithScope(
    MessageStorage.layerMemory.pipe(Layer.provide(ShardingConfig.layerDefaults)),
    Scope.makeUnsafe()
  )
)
const startRunner = (name: string) =>
  build(
    world,
    Layer.buildWithScope(
      Job.toLayer(Effect.gen(function*() {
        yield* Effect.acquireRelease(
          Effect.sync(() => {
            live = [...live, name]
          }),
          () =>
            Effect.sync(() => {
              live = live.filter((other) => other !== name)
            })
        )
        return {
          Run: () =>
            Effect.map(Effect.sleep(1.5 * interval), () => {
              handled++
              return 1
            })
        }
      })).pipe(
        Layer.provideMerge(Sharding.layer),
        Layer.provideMerge(Runners.layerNoop),
        Layer.provide([Layer.succeed(RunnerStorage.RunnerStorage, storageOf(name)), RunnerHealth.layerNoop]),
        Layer.provide(ShardingConfig.layer({
          shardsPerGroup: 1,
          runnerAddress: Option.some(RunnerAddress.make(name, 1)),
          shardLockRefreshInterval: interval,
          shardLockExpiration: expiration,
          refreshAssignmentsInterval: interval,
          entityMessagePollInterval: interval,
          entityReplyPollInterval: interval,
          simulateRemoteSerialization: false
        })),
        Layer.provide(Layer.succeedContext(messages)),
        // The console of the host isn't part of the model.
        Layer.provideMerge(Logger.layer([]))
      ),
      Scope.makeUnsafe()
    )
  )
const runners = [startRunner("a"), startRunner("b")]
const client = build(world, Effect.provide(Job.client, runners[1]))
const caller = world.fork(Effect.provide(client("1").Run({ id: "x" }), runners[1]))

/** The owner of the shard loses the lock storage, before or after any step of its first refreshes. */
export const partition = () => {
  if (lost === "" && world.tasks.length === 0 && world.now < 3 * interval) lost = lock.owner
}

/** @fair */
export const step = () => {
  if (world.runTask(0) || world.now >= horizon) return
  world.runTimer()
}

/** An entity runs on one runner at a time. */
export const oneOwner = () => live.length <= 1

/** It runs only while its runner holds the lock of the shard. */
export const runsUnderTheLock = () => live.every((name) => lock.owner === name && lock.expires > world.now)

/**
 * The request survives the loss of its runner. The next one runs it again.
 *
 * @eventually
 */
export const answers = () => caller.pollUnsafe()?._tag === "Success" && handled >= 1
