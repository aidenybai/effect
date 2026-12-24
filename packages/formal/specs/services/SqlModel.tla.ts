// @heap 10000
// @mutant sql/SqlModel.ts :: delete from ${sql(options.tableName)} where ${sql(idColumn)} = ${id} => delete from ${sql(options.tableName)} where ${sql(idColumn)} <> ${id}
import * as Effect from "effect/Effect"
import * as Reactivity from "effect/reactivity/Reactivity"
import * as Schema from "effect/Schema"
import { Model } from "effect/schema"
import * as SqlClient from "effect/sql/SqlClient"
import type { Connection } from "effect/sql/SqlConnection"
import * as SqlModel from "effect/sql/SqlModel"
import * as Statement from "effect/sql/Statement"
import * as Stream from "effect/Stream"
import { check, World } from "../../src/World.ts"

const world = new World()

class User extends Model.Class<User>("User")({
  id: Model.Field({ select: Schema.Number, update: Schema.Number }),
  name: Schema.String,
  deletedAt: Model.FieldExcept(["insert", "update"])(Schema.NullOr(Schema.String))
}) {}

/** The statements that ran. A deleted user has the id 2. */
let ran: ReadonlyArray<string> = []
const execute = (sql: string, params: ReadonlyArray<unknown>) =>
  Effect.sync(() => {
    ran = [...ran, `${sql} | ${params}`]
    return [{ id: 1, name: "Ann", deletedAt: null }]
  })
const connection: Connection = {
  execute,
  executeRaw: execute,
  executeStream: () => Stream.empty,
  executeValues: () => Effect.succeed([]),
  executeValuesUnprepared: () => Effect.succeed([]),
  executeUnprepared: execute
}
const sql = world.sync(
  SqlClient.make({
    acquirer: Effect.succeed(connection),
    compiler: Statement.makeCompilerSqlite(),
    spanAttributes: [],
    driver: "test"
  }).pipe(Effect.provide(Reactivity.layer))
)

type Operation = "insert" | "insertVoid" | "update" | "updateVoid" | "findById" | "delete"

/** With a column for soft deletes, every statement leaves the deleted rows alone. */
export const statements = (operation: Operation, isSoft: boolean, id: 1 | 2, name: "Ann" | "'; --") => {
  const options = { tableName: "users", spanPrefix: "User", idColumn: "id" } as const
  const users = world.sync(
    (isSoft
      ? SqlModel.makeRepository(User, { ...options, softDeleteColumn: "deletedAt" })
      : SqlModel.makeRepository(User, options))
      .pipe(Effect.provideService(SqlClient.SqlClient, sql))
  )
  const where = isSoft ? `("id" = ? AND "deletedAt" is null)` : `"id" = ?`
  const insert = { name }
  const update = { id, name }
  const [effect, expected] = {
    insert: [users.insert(insert), `insert into "users" ("name") VALUES (?) RETURNING * | ${name}`],
    insertVoid: [users.insertVoid(insert), `insert into "users" ("name") VALUES (?) | ${name}`],
    update: [users.update(update), `update "users" set "name" = ? where ${where} returning * | ${name},${id}`],
    updateVoid: [users.updateVoid(update), `update "users" set "name" = ? where ${where} | ${name},${id}`],
    findById: [users.findById(id), `select * from "users" where ${where} | ${id}`],
    delete: [
      users.delete(id),
      isSoft
        ? `update "users" set "deletedAt" = CURRENT_TIMESTAMP where ${where} | ${id}`
        : `delete from "users" where ${where} | ${id}`
    ]
  }[operation] as [Effect.Effect<unknown, unknown>, string]
  ran = []
  const result = world.sync(effect)
  check(ran.length === 1 && ran[0] === expected, ran.join("\n"))
  const returnsUser = operation === "insert" || operation === "update" || operation === "findById"
  check(returnsUser ? result instanceof User && result.name === "Ann" : result === undefined, operation)
}

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0
