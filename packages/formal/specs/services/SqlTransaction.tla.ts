// @heap 10000
// @mutant sql/SqlClient.ts :: committed = Exit.isSuccess(exit) => committed = true
// @mutant sql/SqlClient.ts :: Context.add(transactionSemaphore, Semaphore.makeUnsafe(1)), => Context.add(transactionSemaphore, Semaphore.makeUnsafe(2)),
// @mutant sql/SqlClient.ts :: ? control("ROLLBACK TO SAVEPOINT", options.rollbackSavepoint(conn, id)) => ? Effect.void
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"
import { SqlDatabase } from "./SqlDatabase.ts"

const world = new World()
const database = new SqlDatabase()
const sql = database.makeClient(world)

const insert = (row: number) => sql.unsafe("INSERT", [row])

let isFailing = false
let called: ReadonlyArray<number> = []
/** The nested transactions that ended well. */
let kept: ReadonlyArray<number> = []

const afterCommit = (row: number) =>
  sql.afterCommit(Effect.sync(() => {
    called = [...called, row]
  }))

const nested = (row: number, canFail: boolean) =>
  sql.withTransaction(Effect.gen(function*() {
    yield* insert(row)
    yield* afterCommit(row)
    if (canFail && isFailing) return yield* Effect.fail("failed")
  })).pipe(
    Effect.andThen(Effect.sync(() => {
      kept = [...kept, row]
    })),
    Effect.catch(() => Effect.void)
  )

/** Two nested transactions share the connection of their parent, and one of them can fail. */
const nesting = sql.withTransaction(Effect.gen(function*() {
  yield* insert(1)
  yield* afterCommit(1)
  yield* Effect.all([nested(2, true), nested(3, false)], { concurrency: 2, discard: true })
}))

let first: Fiber.Fiber<void, unknown> | undefined
let second: Fiber.Fiber<unknown, unknown> | undefined

/**
 * Starts the transaction and another one that waits for the connection.
 *
 * @fair
 */
export const start = () => {
  if (first !== undefined) return
  first = world.fork(nesting)
  second = world.fork(sql.withTransaction(insert(4)))
}

export const failNested = () => {
  isFailing = true
}

let isInterrupted = false
export const interrupt = () => {
  if (isInterrupted || first === undefined || first.pollUnsafe() !== undefined) return
  isInterrupted = true
  first.interruptUnsafe()
}

/** @fair */
export const runTask = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

const has = (row: number) => database.committed.includes(row)

/** No insert outside of a transaction, and savepoints that end in the order that they began. */
export const sendsStatementsInOrder = () => database.unexpected === undefined

/** Every row of a transaction is there or none, without those of nested transactions that failed. */
export const isAtomic = () =>
  has(1)
    ? kept.every(has) && [2, 3].every((row) => !has(row) || kept.includes(row))
    : !has(2) && !has(3)

export const succeedsOnlyIfCommitted = () => first?.pollUnsafe()?._tag !== "Success" || has(1)

export const callsBackOnlyWhatIsCommitted = () => called.every(has)

/** Callbacks run once, in order, and none is lost, even if the fiber was interrupted. */
export const callsBack = () => !world.idle || called.join() === database.committed.filter((row) => row !== 4).join()

const isDone = () => first?.pollUnsafe() !== undefined && second?.pollUnsafe()?._tag === "Success"

export const freesTheConnection = () =>
  !world.idle || first === undefined || (database.saved.length === 0 && isDone() && has(4))

/** @eventually */
export const ends = () => isDone()

/** @refines ./SqlTransaction.tla */
export const refinesTransaction = () => database.refine()
