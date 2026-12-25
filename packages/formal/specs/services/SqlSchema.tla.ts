// @heap 10000
// @mutant sql/SqlError.ts :: const code = numericCode & 0xff => const code = numericCode
// @mutant sql/SqlError.ts :: code === expected || code.startsWith(expected + "_") => code.startsWith(expected)
// @mutant sql/SqlSchema.ts :: ? Effect.asSome(decode(arr[0])) => ? Effect.asSome(decode(arr[arr.length - 1]))
import * as Effect from "effect/Effect"
import * as Schema from "effect/Schema"
import { classifySqliteError } from "effect/sql/SqlError"
import * as SqlSchema from "effect/sql/SqlSchema"
import { check, World } from "../../src/World.ts"

const world = new World()
const Row = Schema.Struct({ n: Schema.NumberFromString })

type Row = "none" | "1" | "2" | "broken"

const run = <A, E>(effect: Effect.Effect<A, E>) => world.sync(Effect.result(effect))

/** Each lookup sends the encoded request once and takes the rows as its name says. */
export const lookups = (first: Row, second: Row, request: 0 | 7) => {
  const rows = [first, second].filter((row) => row !== "none").map((n) => ({ n: n === "broken" ? 0 : n }))
  let requests: ReadonlyArray<unknown> = []
  const options = {
    Request: Schema.NumberFromString,
    Result: Row,
    execute: (request: string) =>
      Effect.sync(() => {
        requests = [...requests, request]
        return rows
      })
  }
  const all = run(SqlSchema.findAll(options)(request))
  const nonEmpty = run(SqlSchema.findNonEmpty(options)(request))
  const one = run(SqlSchema.findOne(options)(request))
  const option = run(SqlSchema.findOneOption(options)(request))
  const nothing = run(SqlSchema.void(options)(request))
  check(requests.length === 5 && requests.every((sent) => sent === String(request)), "requests")

  const isBroken = (row: { readonly n: unknown }) => row.n === 0
  const decoded = rows.map(({ n }) => Number(n))
  if (rows.some(isBroken)) check(all._tag === "Failure" && nonEmpty._tag === "Failure", "a broken row")
  else check(all._tag === "Success" && String(all.success.map(({ n }) => n)) === String(decoded), "findAll")
  check((nonEmpty._tag === "Success") === (all._tag === "Success" && rows.length > 0), "findNonEmpty")
  if (rows.length === 0) {
    check(one._tag === "Failure" && one.failure._tag === "NoSuchElementError", "findOne without rows")
    check(option._tag === "Success" && option.success._tag === "None", "findOneOption without rows")
  } else if (isBroken(rows[0])) {
    check(
      one._tag === "Failure" && one.failure._tag === "SchemaError" && option._tag === "Failure",
      "a broken first row"
    )
  } else {
    check(one._tag === "Success" && one.success.n === decoded[0], "findOne")
    check(
      option._tag === "Success" && option.success._tag === "Some" && option.success.value.n === decoded[0],
      "option"
    )
  }
  check(nothing._tag === "Success" && nothing.success === undefined, "void")
}

/** The names and numbers of https://sqlite.org/rescode.html. */
const codes = {
  SQLITE_ERROR: [1, "UnknownError"],
  SQLITE_PERM: [3, "AuthorizationError"],
  SQLITE_BUSY: [5, "LockTimeoutError"],
  SQLITE_LOCKED: [6, "LockTimeoutError"],
  SQLITE_NOMEM: [7, "UnknownError"],
  SQLITE_FULL: [13, "UnknownError"],
  SQLITE_CANTOPEN: [14, "ConnectionError"],
  SQLITE_CONSTRAINT: [19, "ConstraintError"],
  SQLITE_AUTH: [23, "AuthenticationError"],
  SQLITE_BUSY_SNAPSHOT: [517, "LockTimeoutError"],
  SQLITE_LOCKED_SHAREDCACHE: [262, "LockTimeoutError"],
  SQLITE_CANTOPEN_ISDIR: [526, "ConnectionError"],
  SQLITE_CONSTRAINT_NOTNULL: [1299, "ConstraintError"],
  SQLITE_CONSTRAINT_PRIMARYKEY: [1555, "ConstraintError"],
  SQLITE_CONSTRAINT_UNIQUE: [2067, "UniqueViolation"],
  SQLITE_AUTH_USER: [279, "AuthenticationError"],
  SQLITE_CONSTRAINTS: [255, "UnknownError"]
} as const

/** A driver that gives the name of an error and one that gives its number get the same reason. */
export const sqliteErrors = (name: keyof typeof codes) => {
  const [number, expected] = codes[name]
  const message = "UNIQUE constraint failed: users.name"
  for (
    const cause of [{ code: name, message }, { code: number, message }, {
      code: "ERR_SQLITE_ERROR",
      errno: number,
      message
    }]
  ) {
    const reason = classifySqliteError(cause, { operation: "execute" })
    check(reason._tag === expected && reason.cause === cause, `${name}: ${reason._tag}`)
    check(reason.isRetryable === (expected === "LockTimeoutError" || expected === "ConnectionError"), `${name}: retry`)
    if (reason._tag === "UniqueViolation") check(reason.constraint === "users.name", reason.constraint)
  }
}

/** The laws have no state, but the number of fibers that ran counts as one. @view */
export const view = () => 0
