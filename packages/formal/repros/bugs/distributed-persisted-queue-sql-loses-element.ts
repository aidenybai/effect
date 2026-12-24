// The docs of `PersistedQueue` say "Delivery is at-least-once", and a test ("interrupt") checks that an interrupted
// `take` puts the element back. With the SQL store an interrupted `take` can keep the element for as long as the
// process lives. `take` runs `Queue.take(mailbox)` and the scope around it under `restore`, so the fiber can be
// interrupted after it has the element and before `Effect.addFinalizer`. The element is then still in the `held` set,
// so the store renews its lock for ever: neither this process nor another one gets the row again. The Redis store
// restores interruption around `Queue.take` alone.
//
// Taker A is interrupted while its element is on the way, which leaves the element in the mailbox. Taker B gets it
// without waiting, yields because its operation budget is used up, and is interrupted there. This tries a few
// numbers of steps before the `take` of B, on the default scheduler.
// Run: node repros/bugs/distributed-persisted-queue-sql-loses-element.ts
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Option from "effect/Option"
import * as PersistedQueue from "effect/persistence/PersistedQueue"
import * as Schema from "effect/Schema"
import * as SqlClient from "effect/sql/SqlClient"
// @ts-expect-error the path leads to another project, which only matters when TypeScript emits
import * as SqliteClient from "../../../sql/sqlite-node/src/SqliteClient.ts"

const store = PersistedQueue.makeStoreSql({
  pollInterval: "5 millis",
  lockExpiration: "1 second",
  lockRefreshInterval: "100 millis"
})
const layer = PersistedQueue.layer.pipe(
  Layer.provide(Layer.effect(PersistedQueue.PersistedQueueStore, store)),
  Layer.provideMerge(SqliteClient.layer({ filename: ":memory:" }))
)

const attempt = Effect.fnUntraced(function*(steps: number) {
  const sql = yield* SqlClient.SqlClient
  const queue = yield* PersistedQueue.make({ name: "jobs", schema: Schema.String })
  let handled = false
  const handler = () =>
    Effect.sync(() => {
      handled = true
    })
  const a = yield* Effect.forkChild(queue.take(handler))
  yield* Effect.sleep(1)
  yield* queue.offer("job")
  yield* Effect.yieldNow
  const b = yield* Effect.forkChild(Effect.gen(function*() {
    for (let i = 0; i < steps; i++) yield* Effect.sync(() => i)
    yield* queue.take(handler)
  }))
  a.interruptUnsafe()
  yield* Effect.yieldNow
  yield* Fiber.interrupt(b)
  if (handled) return "handled"
  // Three times the lock expiration.
  const again = yield* queue.take(Effect.succeed).pipe(Effect.timeoutOption("3 seconds"))
  if (Option.isSome(again)) return "redelivered"
  return JSON.stringify(
    (yield* sql`SELECT state, attempts, acquired_at, CURRENT_TIMESTAMP AS now FROM effect_queue`)[0]
  )
}, Effect.provide(layer))

for (let steps = 1990; steps < 2050; steps++) {
  const result = await Effect.runPromise(attempt(steps))
  if (result === "handled" || result === "redelivered") continue
  console.log(`BUG after ${steps} steps: no fiber has the element and nobody can take it`)
  console.log(`  row: ${result}`)
  process.exit(1)
}
console.log("ok: every element was handled or redelivered")
