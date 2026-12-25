// @heap 10000
// @mutant sql/Migrator.ts :: currentId <= latest.value.id => currentId < latest.value.id
// @mutant sql/Migrator.ts :: transactional ? sql.withTransaction(run) : run, => run,
// @mutant sql/Migrator.ts :: _.kind === "Locked" => _.kind === "Failed"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Reactivity from "effect/reactivity/Reactivity"
import * as Migrator from "effect/sql/Migrator"
import * as SqlClient from "effect/sql/SqlClient"
import type { Connection } from "effect/sql/SqlConnection"
import { SqlError, UniqueViolation } from "effect/sql/SqlError"
import * as Statement from "effect/sql/Statement"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

const world = new World()

type Phase = "start" | "read" | "holds" | "done" | "locked" | "failed"

/**
 * A MySQL server with the table of the migrations. A transaction reads what the others committed. An insert of a
 * row that another transaction inserted waits for the end of that transaction.
 */
let isHeld = false
let wake: (() => void) | undefined
const waitForTheOther: Effect.Effect<void> = Effect.suspend(() =>
  isHeld
    ? Effect.andThen(
      Effect.callback<void>((resume) => {
        wake = () => resume(Effect.yieldNow)
      }),
      waitForTheOther
    )
    : Effect.void
)
let latest = 0
let log: ReadonlyArray<number> = []

class Program {
  phase: Phase = "start"
  snapshot = 0
  rows: ReadonlyArray<number> = []
  ran: ReadonlyArray<number> = []
  fiber: Fiber.Fiber<ReadonlyArray<readonly [id: number, name: string]>, unknown> | undefined
  readonly version: number
  readonly sql: SqlClient.SqlClient

  constructor(version: number) {
    this.version = version
    const execute = (sql: string, params: ReadonlyArray<unknown>) =>
      /^(SELECT|INSERT|MIGRATE)/.test(sql)
        ? Effect.andThen(Effect.yieldNow, this.run(sql, params))
        : this.run(sql, params)
    const connection: Connection = {
      execute,
      executeRaw: execute,
      executeStream: () => Stream.empty,
      executeValues: () => Effect.succeed([]),
      executeValuesUnprepared: () => Effect.succeed([]),
      executeUnprepared: execute
    }
    this.sql = world.sync(
      SqlClient.make({
        acquirer: Effect.succeed(connection),
        compiler: Statement.makeCompiler({
          dialect: "mysql",
          placeholder: () => "?",
          onIdentifier: (name) => name,
          onRecordUpdate: () => ["", []],
          onCustom: () => ["", []]
        }),
        spanAttributes: [],
        driver: "test"
      }).pipe(Effect.provide(Reactivity.layer))
    )
  }

  run(sql: string, params: ReadonlyArray<unknown>): Effect.Effect<ReadonlyArray<any>, SqlError> {
    if (sql.startsWith("INSERT")) {
      return Effect.flatMap(waitForTheOther, () => this.insert(params.filter((value) => typeof value === "number")))
    }
    return Effect.sync(() => {
      if (sql.startsWith("SELECT")) {
        if (this.phase === "start") {
          this.phase = "read"
          this.snapshot = latest
        }
        const id = Math.max(latest, ...this.rows)
        return id === 0 ? [] : [{ migration_id: id, name: "", created_at: 0 }]
      }
      if (sql === "MIGRATE") this.ran = [...this.ran, Number(params[0])]
      if (sql === "COMMIT") {
        log = [...log, ...this.ran]
        latest = Math.max(latest, ...this.rows)
        this.end("done")
      }
      if (sql === "ROLLBACK") this.end("failed")
      return []
    })
  }

  insert(rows: ReadonlyArray<number>): Effect.Effect<ReadonlyArray<any>, SqlError> {
    if (rows.some((row) => row <= latest)) {
      this.phase = "locked"
      return Effect.fail(new SqlError({ reason: new UniqueViolation({ cause: "", constraint: "PRIMARY" }) }))
    }
    isHeld = true
    this.phase = "holds"
    this.rows = rows
    return Effect.succeed([])
  }

  end(phase: "done" | "failed"): void {
    const didHold = this.phase === "holds"
    if (this.phase !== "locked") this.phase = phase
    this.rows = []
    this.ran = []
    if (didHold) {
      isHeld = false
      wake?.()
    }
  }

  start(): void {
    const migrate = (id: number) => [`${id}_name`, this.sql.unsafe("MIGRATE", [id])] as const
    const migrations = Array.from({ length: this.version }, (_, index) => migrate(index + 1))
    this.fiber = world.fork(
      Migrator.make({})({ loader: Migrator.fromRecord(Object.fromEntries(migrations) as any) }).pipe(
        Effect.provideService(SqlClient.SqlClient, this.sql)
      )
    )
  }

  /** An interrupted program that didn't get to a transaction has failed as well. */
  get outcome(): Phase {
    const isOver = this.fiber?.pollUnsafe() !== undefined
    return isOver && this.phase !== "done" && this.phase !== "locked" ? "failed" : this.phase
  }
}

const programs = [new Program(1), new Program(2)] as const

/** @fair */
export const start = () => {
  if (programs[0].fiber !== undefined) return
  for (const program of programs) program.start()
}

let isInterrupted = false
export const interrupt = (index: 0 | 1) => {
  const { fiber } = programs[index]
  if (isInterrupted || fiber === undefined || fiber.pollUnsafe() !== undefined) return
  isInterrupted = true
  fiber.interruptUnsafe()
}

/** @fair */
export const runTask = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** A program returns the migrations that it ran, and none when another program was first. */
export const returnsWhatItRan = () =>
  programs.every(({ fiber, outcome, snapshot, version }) => {
    const exit = fiber?.pollUnsafe()
    if (exit === undefined || exit._tag === "Failure") return exit === undefined || isInterrupted
    const expected = outcome === "locked"
      ? []
      : Array.from({ length: version - snapshot }, (_, index) => snapshot + index + 1)
    return outcome !== "failed" && exit.value.map(([id]) => id).join() === expected.join()
  })

/** @eventually */
export const ends = () => programs.every(({ fiber }) => fiber?.pollUnsafe() !== undefined)

/** @refines ./MigratorPrograms.tla */
export const refinesMigrator = () => ({
  latest,
  log,
  phase: new Map(programs.map((program, index) => [index + 1, program.outcome])),
  snapshot: new Map(programs.map(({ snapshot }, index) => [index + 1, snapshot]))
})
