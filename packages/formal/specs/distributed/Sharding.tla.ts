// @heap 10000
// @timeout 300
// @mutant cluster/internal/entityManager.ts :: if (!request.delivered) continue => if (request.delivered) continue
// @mutant cluster/MessageStorage.ts :: ? requestsByPrimaryKey.get(primaryKey) => ? undefined
import * as Entity from "effect/cluster/Entity"
import * as ClusterSchema from "effect/cluster/ClusterSchema"
import * as MessageStorage from "effect/cluster/MessageStorage"
import * as RunnerHealth from "effect/cluster/RunnerHealth"
import * as Runners from "effect/cluster/Runners"
import * as RunnerStorage from "effect/cluster/RunnerStorage"
import * as Sharding from "effect/cluster/Sharding"
import * as ShardingConfig from "effect/cluster/ShardingConfig"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Logger from "effect/Logger"
import * as Rpc from "effect/rpc/Rpc"
import * as Schema from "effect/Schema"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { build } from "./build.ts"

const world = new World()
Math.random = () => 0.5
let runs = 0
let instances = 0
let defects = 0
const Counter = Entity.make("Counter", [
  Rpc.make("Add", {
    payload: { id: Schema.String },
    primaryKey: (payload) => payload.id,
    success: Schema.Number
  }).annotate(ClusterSchema.Persisted, true)
])
const layer = Counter.toLayer(Effect.sync(() => {
  instances++
  return {
    Add: () =>
      Effect.gen(function*() {
        yield* Effect.yieldNow
        if (defects === 1) {
          defects++
          return yield* Effect.die("no")
        }
        return ++runs
      })
  }
})).pipe(
  Layer.provideMerge(Sharding.layer),
  Layer.provideMerge(Runners.layerNoop),
  Layer.provideMerge(MessageStorage.layerMemory),
  Layer.provide([RunnerStorage.layerMemory, RunnerHealth.layerNoop]),
  Layer.provide(ShardingConfig.layer({ shardsPerGroup: 1, simulateRemoteSerialization: false })),
  // The console of the host isn't part of the model.
  Layer.provideMerge(Logger.layer([]))
)
const services = build(world, Layer.buildWithScope(layer, Scope.makeUnsafe()))
const client = build(world, Effect.provide(Counter.client, services))
// The loops that poll storage and refresh locks wait for their next tick. Without them only a retry sets a timer.
world.timers = []

let scenario: "none" | "duplicate" | "defect" | "interrupt" = "none"
let interrupted = false
const callers: Array<Fiber.Fiber<number, unknown>> = []

/** @fair */
export const choose = (next: "duplicate" | "defect" | "interrupt") => {
  if (scenario !== "none") return
  scenario = next
  if (next === "defect") defects = 1
}

/**
 * Two callers send the same request, by its primary key.
 *
 * @fair
 */
export const send = () => {
  if (scenario === "none" || callers.length === 2) return
  callers.push(world.fork(Effect.provide(client("1").Add({ id: "x" }), services)))
}

export const interrupt = () => {
  if (scenario !== "interrupt" || interrupted || callers.length === 0) return
  interrupted = true
  callers[0].interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

/** @fair */
export const timer = () => {
  if (world.tasks.length === 0) world.runTimer()
}

/** The primary key makes both sends one request, and it runs to its end once. */
export const runsOnce = () => runs <= 1

const exits = () => callers.map((caller) => caller.pollUnsafe())

/** Every caller gets the one reply. */
export const sameReply = () =>
  exits().every((exit, index) =>
    exit === undefined || (exit._tag === "Success" ? exit.value === 1 && runs === 1 : interrupted)
  )

/** @eventually */
export const ends = () => callers.length === 2 && exits().every((exit) => exit !== undefined)
