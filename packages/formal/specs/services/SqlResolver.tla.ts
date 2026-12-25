// @heap 10000
// @mutant sql/SqlResolver.ts :: return currentTransaction && Equal.byReferenceUnsafe(currentTransaction) => return undefined
// @mutant sql/SqlResolver.ts :: request.completeUnsafe(constNoSuchElement) => request.uninterruptible
// @mutant sql/SqlResolver.ts :: previous.completeUnsafe(exit) => previous.uninterruptible
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Reactivity from "effect/reactivity/Reactivity"
import * as Schema from "effect/Schema"
import * as SqlClient from "effect/sql/SqlClient"
import type { Connection } from "effect/sql/SqlConnection"
import * as SqlResolver from "effect/sql/SqlResolver"
import * as Statement from "effect/sql/Statement"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

const world = new World()

type Phase = "new" | "waiting" | "running" | "answered" | "interrupted"

/** The requests of SqlResolverRequests.tla and one with an id that can't be encoded. */
class Request {
  phase: Phase = "new"
  answer: "none" | "row" | "missing" | "wrong" = "none"
  readonly id: number
  readonly home: number
  constructor(id: number, home: number) {
    this.id = id
    this.home = home
  }
}
const requests = [new Request(1, 0), new Request(1, 0), new Request(2, 1)] as const
const invalid = new Request(-1, 0)

let batches: ReadonlyArray<ReadonlyArray<number>> = []
/** A query asked for an id twice, for one that nobody needed, or in the wrong transaction. */
let sentTheWrongIds = false

/** A connection of the pool: 0 for statements outside of a transaction, and 1 for the transaction. */
const makeConnection = (home: number): Connection => {
  const execute = (sql: string, params: ReadonlyArray<unknown>) => {
    if (!sql.startsWith("SELECT")) return Effect.succeed([])
    return Effect.suspend(() => {
      const waiting = requests.filter((request) => request.phase === "waiting" && request.home === home)
      const ids = new Set(waiting.map(({ id }) => id))
      if (params.length !== ids.size || !params.every((id) => ids.has(Number(id)))) sentTheWrongIds = true
      for (const request of waiting) request.phase = "running"
      const batch = waiting.map((request) => requests.indexOf(request) + 1)
      batches = [...batches, batch]
      return Effect.andThen(
        Effect.yieldNow,
        Effect.sync(() => {
          batches = batches.filter((other) => other !== batch)
          return params.includes(1) ? [{ id: 1 }] : []
        })
      )
    })
  }
  return {
    execute,
    executeRaw: execute,
    executeStream: () => Stream.empty,
    executeValues: () => Effect.succeed([]),
    executeValuesUnprepared: () => Effect.succeed([]),
    executeUnprepared: execute
  }
}

const sql = world.sync(
  SqlClient.make({
    acquirer: Effect.succeed(makeConnection(0)),
    transactionAcquirer: Effect.succeed(makeConnection(1)),
    compiler: Statement.makeCompilerSqlite(),
    spanAttributes: [],
    driver: "test"
  }).pipe(Effect.provide(Reactivity.layer))
)

const Id = Schema.Number.check(Schema.isGreaterThan(0))
const findById = SqlResolver.request(SqlResolver.findById({
  Id,
  Result: Schema.Struct({ id: Schema.Number }),
  ResultId: ({ id }) => id,
  execute: (ids) => sql`SELECT ${sql.csv(ids.map((id) => sql`${id}`))}`
}))

const find = (request: Request) =>
  Effect.suspend(() => {
    request.phase = "waiting"
    return findById(request.id)
  }).pipe(
    Effect.onExit((exit) =>
      Effect.sync(() => {
        if (exit._tag === "Success") {
          request.phase = "answered"
          request.answer = exit.value.id === request.id ? "row" : "wrong"
          return
        }
        const reason = exit.cause.reasons[0]
        request.phase = reason._tag === "Interrupt" ? "interrupted" : "answered"
        if (reason._tag === "Fail") request.answer = reason.error._tag === "NoSuchElementError" ? "missing" : "wrong"
        if (reason._tag === "Die") request.answer = "wrong"
      })
    ),
    Effect.exit
  )

let fibers: ReadonlyArray<Fiber.Fiber<unknown, unknown>> = []

const programs: ReadonlyArray<Effect.Effect<unknown, unknown>> = [
  find(requests[0]),
  Effect.all([find(requests[1]), find(invalid)], { concurrency: 2 }),
  sql.withTransaction(find(requests[2]))
]

/** @fair */
export const start = () => {
  if (fibers.length < programs.length) fibers = [...fibers, world.fork(programs[fibers.length])]
}

let isInterrupted = false
export const interrupt = (index: 0 | 1 | 2) => {
  if (isInterrupted || index >= fibers.length || requests[index].phase === "answered") return
  isInterrupted = true
  fibers[index].interruptUnsafe()
}

/** @fair */
export const runTask = (index: 0 | 1 | 2 | 3 | 4) => {
  world.runTask(index)
}

export const asksForEachIdOnce = () => !sentTheWrongIds

/** The id that can't be encoded fails on its own, and never reaches a query. */
export const failsAlone = () => invalid.phase !== "answered" || invalid.answer === "wrong"

/** @eventually */
export const ends = () => [...requests, invalid].every(({ phase }) => phase === "answered" || phase === "interrupted")

/** @refines ./SqlResolverRequests.tla Spec */
export const refinesResolver = () => ({
  phase: new Map(requests.map(({ phase }, index) => [index + 1, phase])),
  batches: new Set(batches.map((batch) => new Set(batch))),
  answer: new Map(requests.map(({ answer }, index) => [index + 1, answer]))
})
