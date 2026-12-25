// An empty `sql.in([])` after IN compiles to a comparison that is false (#9758), because PostgreSQL and others
// reject `IN ()`. The compiler leaves out line comments, but it takes `--` inside a string or a quoted name for
// one too. The rest of the line then still gets `IN ()`: "syntax error at or near )" in PostgreSQL.
import * as Effect from "effect/Effect"
import * as Statement from "effect/sql/Statement"

const compiler = Statement.makeCompiler({
  dialect: "mysql",
  placeholder: () => "?",
  onIdentifier: Statement.defaultEscape("`"),
  onRecordUpdate: () => ["", []],
  onCustom: () => ["", []]
})
const sql = Statement.make(Effect.never, compiler, [], undefined)

const [plain] = sql`SELECT * FROM t WHERE name <> '-' AND id IN ${sql.in([])}`.compile()
const [dashes] = sql`SELECT * FROM t WHERE name <> '--' AND id IN ${sql.in([])}`.compile()
console.log(plain)
console.log(dashes)
if (dashes.endsWith("IN ()")) process.exitCode = 1
