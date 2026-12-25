// @heap 10000
// @mutant sql/Statement.ts :: return c + str.replace(re, double).replace(/\./g, dot) + c => return c + str.replace(/\./g, dot) + c
// @mutant sql/Statement.ts :: if (cached !== undefined && placeholderOverride === undefined) { => if (cached !== undefined) {
// @mutant sql/Statement.ts :: segments.push.apply(segments, convertLiteralOrFragment(clauses[i])) => segments.push.apply(segments, convertLiteralOrFragment(clauses[0]))
// @mutant sql/Statement.ts :: if (segment.omit.length > 0) { => if (segment.omit.length > 1) {
import * as Effect from "effect/Effect"
import * as Statement from "effect/sql/Statement"
import { check } from "../../src/World.ts"

type Dialect = "sqlite" | "pg"
const numbered = Statement.makeCompiler({
  dialect: "pg",
  placeholder: (index) => `$${index}`,
  onIdentifier: Statement.defaultEscape("\""),
  onRecordUpdate: (placeholders, alias, columns, values, returning) => [
    `(values ${placeholders}) AS ${alias}${columns}${returning ? ` RETURNING ${returning[0]}` : ""}`,
    values.flat().concat(returning ? returning[1] : [])
  ],
  onCustom: () => ["", []]
})
const make = (compiler: Statement.Compiler) => Statement.make(Effect.never, compiler, [], undefined)
const constructors = { sqlite: make(Statement.makeCompilerSqlite()), pg: make(numbered) }

/** Reads an identifier as SQL does. It gives the names and the text after them. */
const readIdentifier = (text: string) => {
  const names: Array<string> = []
  let at = 0
  while (text[at] === "\"") {
    let name = ""
    for (at++; text[at] !== "\"" || text[at + 1] === "\""; at++) {
      check(at < text.length, `the quote doesn't end: ${text}`)
      if (text[at] === "\"") at++
      name += text[at]
    }
    names.push(name)
    at += text[at + 1] === "." ? 2 : 1
  }
  return { names, rest: text.slice(at) }
}

type Char = "" | "\"" | "." | "a" | "$1"

/** `RoundTrip` and `EndsThere` of SqlIdentifier.tla on the source. */
export const identifiersStayInTheirQuotes = (a: Char, b: Char, c: Char, d: Char) => {
  const name = a + b + c + d
  const sql = constructors.sqlite
  const { names, rest } = readIdentifier(sql`${sql(name)} = ${1}`.compile()[0])
  check(names.join(".") === name && names.length === name.split(".").length, `${name}: ${names}`)
  check(rest === " = ?", `${name} left its quotes: ${rest}`)
}

type Piece = "text" | "value" | "in" | "none in" | "insert" | "update" | "and" | "returning" | "statement" | "csv"

/** One piece of a statement, and the values that it has to bind in this order. */
const piece = (sql: Statement.Constructor, kind: Piece, id: string): [unknown, Array<string>] => {
  const [x, y, z] = [`${id}x`, `${id}y`, `${id}z`]
  const equals = (value: string) => sql`n = ${value}`
  switch (kind) {
    case "text":
      return [sql.literal("now()"), []]
    case "value":
      return [x, [x]]
    case "in":
      return [sql.in("n", [x, y]), [x, y]]
    case "none in":
      return [sql.in("n", []), []]
    case "insert":
      return [sql.insert([{ n: x, m: y }, { n: z, m: x }]), [x, y, z, x]]
    case "update":
      return [sql.update({ n: x, id: "unused", m: y }, ["id"]), [x, y]]
    case "and":
      return [sql.and([equals(x), "1 = 1", sql.or([equals(y), equals(z)])]), [x, y, z]]
    case "returning":
      return [sql.insert({ n: x }).returning(sql`m + ${y}`), [x, y]]
    case "statement":
      return [sql`(SELECT ${x} WHERE ${equals(y)})`, [x, y]]
    case "csv":
      return [sql.csv("ORDER BY", ["n", equals(x), equals(y)]), [x, y]]
  }
}

/** Placeholder n of the text is for parameter n, in the order of the text. Each value is bound where it was. */
export const placeholdersMatchTheirValues = (dialect: Dialect, a: Piece, b: Piece, c: Piece) => {
  const sql = constructors[dialect]
  const pieces = [piece(sql, a, "a"), piece(sql, b, "b"), piece(sql, c, "c")]
  const statement = sql`${pieces[0][0]} ; ${pieces[1][0]} ; ${pieces[2][0]}`
  const [text, params] = statement.compile()
  check(String(params) === String(pieces.flatMap(([, values]) => values)), `${text}: ${params}`)
  const placeholders = text.match(/\$\d+|\?/g) ?? []
  const expected = params.map((_, index) => dialect === "pg" ? `$${index + 1}` : "?")
  check(String(placeholders) === String(expected), text)

  const alone = pieces.map(([part]) => sql`${part}`.compile()[0].replace(/\$\d+/g, "$"))
  check(text.replace(/\$\d+/g, "$") === alone.join(" ; "), `the text of a piece depends on the others: ${text}`)
  check(statement.compile() === statement.compile(), "compiled twice")
}

export const updateValues = (rows: 1 | 2 | 3, hasReturning: boolean, before: boolean) => {
  const sql = constructors.pg
  const values = Array.from({ length: rows }, (_, row) => ({ id: `${row}i`, name: `${row}n` }))
  const helper = sql.updateValues(values as never, "data")
  const returning = sql`id + ${"last"}`
  check(returning.compile()[0] === "id + $1", "a fragment alone")
  const [text, params] = sql`${before ? sql`${"first"}` : sql.literal("")} FROM ${
    hasReturning ? helper.returning(returning) : helper
  }`.compile()
  const expected = [...(before ? ["first"] : []), ...values.flatMap(Object.values), ...(hasReturning ? ["last"] : [])]
  check(String(params) === String(expected), `${text}: ${params}`)
  check(String(text.match(/\$\d+/g)) === String(expected.map((_, index) => `$${index + 1}`)), text)
}

/**
 * An empty list after IN never compiles to `IN ()`, which most databases reject. The text before it on the line
 * has no `--`: repros/bugs/services-sql-empty-in-comment.ts.
 */
export const emptyIn = (
  dialect: Dialect,
  before: "a IN " | "a in\n" | "a NOT IN " | "a  not  IN " | "'-' <> a AND b IN "
) => {
  const sql = constructors[dialect]
  const [text, params] = sql`SELECT ${1} WHERE ${sql.literal(before)}${sql.in([])} AND ${2}`.compile()
  check(!/IN\s*\(\)/i.test(text), text)
  check(String(params) === "1,2", "params")
  const isNegated = /not/i.test(before)
  if (dialect === "pg") check(text.includes(isNegated ? "<> ALL('{}')" : "= ANY('{}')"), text)
  check(sql`SELECT f${sql.in([])}`.compile()[0] === "SELECT f()", "a call without arguments")
}

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0
