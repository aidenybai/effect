// @heap 10000
// @mutant sql/SqlClient.ts :: hasEnded(afterCommitBuffers.get(transaction)) || endedByDatabase(transaction[0]) => endedByDatabase(transaction[0])
// @mutant sql/SqlClient.ts :: Effect.andThen(restore(semaphore.takeScoped(1)), available) => available
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import { World } from "../../src/World.ts"
import { SqlDatabase } from "./SqlDatabase.ts"

const world = new World()
const database = new SqlDatabase()
const sql = database.makeClient(world)

let late: "waits" | "ran" | "failed" = "waits"

/** The insert of a fiber that can outlive the transaction whose context it has. */
const lateInsert = Effect.andThen(Effect.yieldNow, sql.unsafe("INSERT", [2])).pipe(
  Effect.match({
    onFailure: () => {
      late = "failed"
    },
    onSuccess: () => {
      late = "ran"
    }
  })
)

const first = world.fork(sql.withTransaction(Effect.gen(function*() {
  yield* sql.unsafe("INSERT", [1])
  yield* Effect.forkDetach(lateInsert)
  yield* Effect.yieldNow
})))
const second = world.fork(sql.withTransaction(sql.unsafe("INSERT", [3])))
const fibers = [first, second] as const

let isInterrupted = false
export const interrupt = (index: 0 | 1) => {
  if (isInterrupted || fibers[index].pollUnsafe() !== undefined) return
  isInterrupted = true
  fibers[index].interruptUnsafe()
}

/** @fair */
export const runTask = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** The late insert runs in its own transaction or fails. It never joins the one of another fiber. */
export const staysInItsTransaction = () =>
  [database.work, ...database.saved].every((rows) => !rows.includes(2) || rows.includes(1))

export const answersTheLateInsert = () =>
  !(world.idle && database.committed.includes(1)) || (late === "ran") === database.committed.includes(2)

const isDone = () => fibers.every((fiber) => fiber.pollUnsafe() !== undefined)

export const sendsStatementsInOrder = () => database.unexpected === undefined

export const freesTheConnection = () => !world.idle || (database.saved.length === 0 && isDone())

/** No statement meets a transaction that another fiber has opened. */
export const failsOnlyWhenInterrupted = () =>
  fibers.every((fiber) => {
    const exit = fiber.pollUnsafe()
    return exit === undefined || exit._tag === "Success" || (isInterrupted && Cause.hasInterruptsOnly(exit.cause))
  })

/** @eventually */
export const ends = () => isDone()
