import * as Effect from "effect/Effect"
import * as Reactivity from "effect/reactivity/Reactivity"
import * as Semaphore from "effect/Semaphore"
import * as SqlClient from "effect/sql/SqlClient"
import type { Connection } from "effect/sql/SqlConnection"
import * as Statement from "effect/sql/Statement"
import * as Stream from "effect/Stream"
import type { World } from "../../src/World.ts"

/**
 * A database with one connection that runs the statements that Effect sends to SQLite. A statement is on
 * its way at once, and its answer comes later. Every row is a number from 1 to 4.
 *
 * @stability unstable
 * @since 4.0.0
 */
export class SqlDatabase {
  committed: ReadonlyArray<number> = []
  work: ReadonlyArray<number> = []
  /** The copy of BEGIN and those of the open savepoints. */
  saved: ReadonlyArray<ReadonlyArray<number>> = []
  /** The first statement that came when it can't. It isn't thrown, or Effect goes on with a defect that tla-ts can't show. */
  unexpected: string | undefined

  run(sql: string, row: unknown): void {
    const { saved, work } = this
    const refuse = (message: string) => {
      this.unexpected ??= message
    }
    const last = saved.length - 1
    switch (sql) {
      case "BEGIN":
        if (saved.length > 0) return refuse("BEGIN inside a transaction")
        this.saved = [work]
        return
      case "COMMIT":
        if (saved.length !== 1) return refuse("COMMIT with an open savepoint or without a transaction")
        this.saved = []
        this.committed = work
        return
      case "ROLLBACK":
        if (saved.length !== 1) return refuse("ROLLBACK with an open savepoint or without a transaction")
        this.work = saved[0]
        this.saved = []
        return
      case `SAVEPOINT effect_sql_${saved.length}`:
        if (saved.length === 0) return refuse("SAVEPOINT outside a transaction")
        this.saved = [...saved, work]
        return
      case `ROLLBACK TO SAVEPOINT effect_sql_${last}`:
        this.work = saved[last]
        return
      case `RELEASE SAVEPOINT effect_sql_${last}`:
        this.saved = saved.slice(0, -1)
        return
      case "INSERT":
        if (saved.length === 0) return refuse("an insert of a transaction ran outside of it")
        this.work = [...work, Number(row)]
        return
    }
    refuse(`unexpected statement: ${sql} with ${saved.length} levels`)
  }

  makeClient(world: World): SqlClient.SqlClient {
    const execute = (sql: string, params: ReadonlyArray<unknown>) =>
      Effect.andThen(Effect.sync(() => this.run(sql, params[0])), Effect.as(Effect.yieldNow, []))
    const connection: Connection = {
      execute,
      executeRaw: execute,
      executeStream: () => Stream.empty,
      executeValues: execute,
      executeValuesUnprepared: execute,
      executeUnprepared: execute
    }
    return world.sync(
      SqlClient.make({
        ...SqlClient.makeSqliteAcquirers({
          connection: Effect.succeed(connection),
          semaphore: Semaphore.makeUnsafe(1),
          isTransaction: () => this.saved.length > 0
        }),
        compiler: Statement.makeCompilerSqlite(),
        spanAttributes: [],
        driver: "test",
        releaseSavepoint: (name) => `RELEASE SAVEPOINT ${name}`
      }).pipe(Effect.provide(Reactivity.layer))
    )
  }

  /** The variables of SqlTransaction.tla with a depth of 2. */
  refine() {
    const pad = (levels: ReadonlyArray<ReadonlyArray<number>>) =>
      new Map([0, 1].map((level) => [level + 1, new Set(levels[level] ?? [])]))
    const { committed, saved, work } = this
    return {
      committed: new Set(committed),
      work: new Set(work),
      saved: pad(saved),
      depth: saved.length,
      own: pad(saved.map((start, level) => (saved[level + 1] ?? work).filter((row) => !start.includes(row))))
    }
  }
}
