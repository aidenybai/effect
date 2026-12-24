// `ArrayHelper.value`, the values of `sql.in`, can hold fragments, such as the typed parameters of
// `sql.json(...)` for PostgreSQL or `sql.param(...)` for ClickHouse and SQL Server. `sql.insert`, `sql.update`
// and the template bind the value of a fragment, but `sql.in` binds the fragment object itself. The query runs
// and compares with the wrong value: `data IN ${sql.in([sql.json(x)])}` finds nothing where
// `data = ${sql.json(x)}` finds the row.
import * as Effect from "effect/Effect"
import * as Statement from "effect/sql/Statement"

const sql = Statement.make(Effect.never, Statement.makeCompilerSqlite(), [], undefined)
const one = Statement.fragment([Statement.parameter(1)])

const [, inserted] = sql`INSERT INTO t ${sql.insert({ id: one })}`.compile()
const [, compared] = sql`SELECT * FROM t WHERE id = ${one}`.compile()
const [text, listed] = sql`SELECT * FROM t WHERE id IN ${sql.in([one])}`.compile()
console.log("insert:", inserted)
console.log("=:     ", compared)
console.log("in:    ", listed, text)
if (listed[0] !== 1) process.exitCode = 1
