// @heap 10000
// @mutant schema/Model.ts :: oe.pipe(Option.filter(Predicate.isNotNull), Option.some) => Option.map(oe, Option.some)
// @mutant schema/Model.ts :: update: UndefinedOr.map(Schema.OptionFromNullOr), => update: UndefinedOr.map(optionalOption),
// @mutant schema/Model.ts :: SchemaGetter.map(SchemaGetter.dateTimeUtcFromInput(), DateTime.removeTime) => SchemaGetter.dateTimeUtcFromInput()
import * as DateTime from "effect/DateTime"
import * as Exit from "effect/Exit"
import * as Option from "effect/Option"
import * as Schema from "effect/Schema"
import * as Model from "effect/schema/Model"
import { check, World } from "../../src/World.ts"

// tla-ts can't run the crypto of the host, so each draw gives other bytes by counting.
let draws = 0
Object.defineProperty(globalThis, "crypto", {
  value: {
    getRandomValues: (bytes: Uint8Array) => {
      draws++
      for (let i = 0; i < bytes.length; i++) bytes[i] = (draws * 31 + i * 7) % 256
      return bytes
    }
  }
})

type Variant = "select" | "insert" | "update" | "json" | "jsonCreate" | "jsonUpdate"

const day = 86_400_000
const world = new World()
world.now = day + 5

type Field =
  | "GeneratedByDb"
  | "GeneratedByApp"
  | "Sensitive"
  | "FieldOption"
  | "FieldOptionOfField"
  | "BooleanSqlite"
  | "JsonFromString"
  | "DateTimeInsert"
  | "DateTimeInsertFromDate"
  | "DateTimeInsertFromNumber"
  | "DateTimeUpdate"
  | "DateTimeUpdateFromDate"
  | "DateTimeUpdateFromNumber"

const fields: Record<Field, any> = {
  GeneratedByDb: Model.GeneratedByDb(Schema.String),
  GeneratedByApp: Model.GeneratedByApp(Schema.String),
  Sensitive: Model.Sensitive(Schema.String),
  FieldOption: Model.FieldOption(Schema.String),
  FieldOptionOfField: Model.FieldOption(Model.GeneratedByDb(Schema.String)),
  BooleanSqlite: Model.BooleanSqlite,
  JsonFromString: Model.JsonFromString(Schema.Struct({ a: Schema.Date })),
  DateTimeInsert: Model.DateTimeInsert,
  DateTimeInsertFromDate: Model.DateTimeInsertFromDate,
  DateTimeInsertFromNumber: Model.DateTimeInsertFromNumber,
  DateTimeUpdate: Model.DateTimeUpdate,
  DateTimeUpdateFromDate: Model.DateTimeUpdateFromDate,
  DateTimeUpdateFromNumber: Model.DateTimeUpdateFromNumber
}

const database = ["select", "insert", "update"]
const time = "1970-01-02T00:00:00.005Z"

/** The variants that the documentation gives each field. */
const presence: Record<Field, ReadonlyArray<string>> = {
  GeneratedByDb: ["select", "json"],
  GeneratedByApp: ["select", "insert", "update", "json"],
  Sensitive: database,
  FieldOption: [...database, "json", "jsonCreate", "jsonUpdate"],
  FieldOptionOfField: ["select", "json"],
  BooleanSqlite: [...database, "json", "jsonCreate", "jsonUpdate"],
  JsonFromString: [...database, "json", "jsonCreate", "jsonUpdate"],
  DateTimeInsert: ["select", "insert", "json"],
  DateTimeInsertFromDate: ["select", "insert", "json"],
  DateTimeInsertFromNumber: ["select", "insert", "json"],
  DateTimeUpdate: [...database, "json"],
  DateTimeUpdateFromDate: [...database, "json"],
  DateTimeUpdateFromNumber: [...database, "json"]
}

/** The encoded form of the value of a field in a variant. */
const encodedOf = (field: Field, variant: Variant): unknown => {
  const isDatabase = database.includes(variant)
  switch (field) {
    case "BooleanSqlite":
      return isDatabase ? 1 : true
    case "JsonFromString":
      return isDatabase ? `{"a":"${time}"}` : { a: new Date(day + 5) }
    case "DateTimeInsertFromDate":
    case "DateTimeUpdateFromDate":
      return isDatabase ? new Date(day + 5) : time
    case "DateTimeInsertFromNumber":
    case "DateTimeUpdateFromNumber":
      return day + 5
    case "DateTimeInsert":
    case "DateTimeUpdate":
      return time
    default:
      return "s"
  }
}

const decode = (schema: any, value: unknown): Exit.Exit<any, unknown> =>
  Schema.decodeUnknownExit(schema as Schema.Codec<any, any>)(value)
const encode = (schema: any, value: unknown): any => Schema.encodeUnknownSync(schema as Schema.Codec<any, any>)(value)
const show = (value: unknown) => value instanceof Date ? `date ${value.toISOString()}` : JSON.stringify(value)

/** Each field is in the variants that the documentation says, and its values have the encoding of the variant. */
export const fieldsHaveTheirVariants = (field: Field, variant: Variant) => {
  const Table: any = (Model.Class as any)("Table")({ id: Schema.Number, field: fields[field] })
  const schema = Table[variant]
  const isPresent = presence[field].includes(variant)
  check(Object.keys(schema.fields).join() === (isPresent ? "id,field" : "id"), `${Object.keys(schema.fields)}`)
  if (!isPresent) return
  const encoded = encodedOf(field, variant)
  const exit = decode(schema, { id: 1, field: encoded })
  check(Exit.isSuccess(exit), `rejects ${show(encoded)}`)
  if (Exit.isSuccess(exit)) {
    const back = encode(schema, exit.value)
    check(show(back.field) === show(encoded), `${show(encoded)} becomes ${show(back.field)}`)
  }
  if (field.startsWith("DateTime") && Exit.isSuccess(exit)) {
    check(DateTime.toEpochMillis(exit.value.field) === day + 5, "another time")
  }
}

/** An optional field is null in the database, and may be null or missing in JSON. */
export const optionalFieldsMayBeAbsent = (variant: Variant, value: "s" | "null" | "missing" | "number") => {
  const Table: any = (Model.Class as any)("Table")({ field: Model.FieldOption(Schema.String) })
  const input = value === "missing" ? {} : { field: value === "null" ? null : value === "number" ? 1 : value }
  const exit = decode(Table[variant], input)
  const isDatabase = database.includes(variant)
  check(Exit.isSuccess(exit) === (value !== "number" && !(isDatabase && value === "missing")), "accepts another input")
  if (Exit.isFailure(exit)) return
  check(value === "s" ? Option.contains(exit.value.field, "s") : Option.isNone(exit.value.field), "another option")
  const back = encode(Table[variant], exit.value)
  const expected = value === "s" ? { field: "s" } : isDatabase ? { field: null } : {}
  check(show(back) === show(expected), `encodes to ${show(back)}`)
}

type Stamp = "Insert" | "InsertFromDate" | "InsertFromNumber" | "Update" | "UpdateFromDate" | "UpdateFromNumber"

/** A time is the current one, unless the constructor gets another. Only constructors fill it in. */
export const timesAreFilledIn = (stamp: Stamp, variant: "insert" | "update", isGiven: boolean) => {
  const Table: any = (Model.Class as any)("Table")({ id: Schema.Number, at: fields[`DateTime${stamp}`] })
  const schema = Table[variant]
  if (variant === "update" && stamp.startsWith("Insert")) return check(!("at" in schema.fields), "has the time")
  const other = DateTime.makeUnsafe(7)
  const made: any = world.sync(schema.makeEffect({ id: 1, ...(isGiven ? { at: Model.Override(other) } : {}) }))
  check(DateTime.toEpochMillis(made.at) === (isGiven ? 7 : day + 5), `the time is ${show(made.at)}`)
  check(Exit.isFailure(decode(schema, { id: 1 })), "decoding fills in the time")
}

/** A date has no time of day, and is written as one. */
export const datesHaveNoTime = (text: "1970-01-02" | "1970-01-02T10:00:00Z" | "", isMade: boolean) => {
  if (isMade) {
    const made: any = world.sync(Schema.Struct({ on: Model.DateWithNow }).makeEffect({}))
    return check(DateTime.toEpochMillis(made.on) === day, `today is ${show(made.on)}`)
  }
  const exit = decode(Model.Date, text)
  check(Exit.isSuccess(exit) === (text !== ""), "accepts another text")
  if (Exit.isSuccess(exit)) {
    check(DateTime.toEpochMillis(exit.value) === day, "keeps the time of day")
    check(encode(Model.Date, exit.value) === "1970-01-02", "writes another text")
  }
}

const Id = Schema.String.pipe(Schema.brand("Id"))
const Bytes = Model.Uint8Array.pipe(Schema.brand("Id"))

const hex = (bytes: Uint8Array) => Array.from(bytes, (byte) => byte.toString(16).padStart(2, "0")).join("")

/** An insert makes a new UUID of the version when it gets none, and v7 ones grow. */
export const insertsMakeIds = (version: "v4" | "v4Bytes" | "v7", isGiven: boolean) => {
  const field = version === "v4"
    ? Model.UuidV4Insert(Id)
    : version === "v7"
    ? Model.UuidV7Insert(Id)
    : Model.UuidV4BytesInsert(Bytes)
  const Table: any = (Model.Class as any)("Table")({ id: field })
  const own = version === "v4Bytes" ? new Uint8Array(16) : "own"
  const make = (): any => (world.sync(Table.insert.makeEffect(isGiven ? { id: own } : {})) as any).id
  const [first, second] = [make(), make()]
  if (isGiven) return check(first === own && second === own, "replaces the id")
  const texts = [first, second].map((id) => typeof id === "string" ? id.replaceAll("-", "") : hex(id))
  for (const text of texts) {
    check(/^[0-9a-f]{12}[47][0-9a-f]{3}[89ab][0-9a-f]{15}$/.test(text), `${text} isn't a UUID`)
    check(text[12] === (version === "v7" ? "7" : "4"), `${text} has another version`)
  }
  check(texts[0] !== texts[1], "makes the same id twice")
  if (version === "v7") {
    check(Number.parseInt(texts[0].slice(0, 12), 16) >= day + 5 && texts[0] < texts[1], "the ids don't grow")
  }
  check(Exit.isFailure(decode(Table.insert, {})), "decoding makes an id")
}

/**
 * The laws only change the counters of fibers and ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
