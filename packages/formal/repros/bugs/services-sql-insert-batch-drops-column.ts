// `SqlModel.makeResolvers` puts inserts that run at once into one statement. `sql.insert` takes the columns of
// that statement from its first row only. A field that the first row leaves out (`Schema.optionalKey`) is then
// left out of every other row too: the insert succeeds and the value is lost without an error. The other order
// of the same two inserts stores it.
import * as Effect from "effect/Effect"
import * as Reactivity from "effect/reactivity/Reactivity"
import * as Schema from "effect/Schema"
import { Model } from "effect/schema"
import { SqlClient, SqlModel, SqlResolver, Statement } from "effect/sql"
import type { Connection } from "effect/sql/SqlConnection"
import * as Stream from "effect/Stream"
import { DatabaseSync } from "node:sqlite"

const database = new DatabaseSync(":memory:")
database.exec("CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT, nick TEXT)")

const execute = (sql: string, params: ReadonlyArray<unknown>) =>
  Effect.sync(() => database.prepare(sql).all(...params as ReadonlyArray<string>))
const connection: Connection = {
  execute,
  executeRaw: execute,
  executeStream: () => Stream.empty,
  executeValues: () => Effect.succeed([]),
  executeValuesUnprepared: () => Effect.succeed([]),
  executeUnprepared: execute
}

class User extends Model.Class<User>("User")({
  id: Model.Field({ select: Schema.Number, update: Schema.Number }),
  name: Schema.String,
  nick: Schema.optionalKey(Schema.NullOr(Schema.String))
}) {}

const program = Effect.gen(function*() {
  const sql = yield* SqlClient.make({
    acquirer: Effect.succeed(connection),
    compiler: Statement.makeCompilerSqlite(),
    spanAttributes: [],
    driver: "sqlite"
  })
  const resolvers = yield* SqlModel.makeResolvers(User, {
    tableName: "users",
    spanPrefix: "User",
    idColumn: "id"
  }).pipe(Effect.provideService(SqlClient.SqlClient, sql))
  const insert = SqlResolver.request(resolvers.insert)
  yield* Effect.all([insert({ name: "Ann" }), insert({ name: "Bob", nick: "bobby" })], { concurrency: 2 })
  yield* Effect.all([insert({ name: "Cid", nick: "ciddy" }), insert({ name: "Dan" })], { concurrency: 2 })
})
await Effect.runPromise(program.pipe(Effect.provide(Reactivity.layer), Effect.scoped))

const rows = database.prepare("SELECT name, nick FROM users ORDER BY id").all()
for (const { name, nick } of rows) console.log(name, nick)
if (rows[1].nick !== "bobby") process.exitCode = 1
