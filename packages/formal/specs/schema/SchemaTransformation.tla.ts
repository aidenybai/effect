// @heap 10000
// @mutant SchemaTransformation.ts :: Object.is(n, -0) ? "-0" : globalThis.String(n) => globalThis.String(n)
// @mutant SchemaTransformation.ts :: ot.pipe(Option.filter(Predicate.isNotUndefined), Option.some) => Option.some(ot) as any
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that decode.
import "./utf8.ts"
import * as BigDecimal from "effect/BigDecimal"
import * as ByteSize from "effect/ByteSize"
import * as DateTime from "effect/DateTime"
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Equal from "effect/Equal"
import * as Option from "effect/Option"
import * as SchemaGetter from "effect/SchemaGetter"
import * as SchemaTransformation from "effect/SchemaTransformation"
import { check } from "../../src/World.ts"

// Equal hashes some values by a random number, which tla-ts can't read. One hash for them all changes no result.
Math.random = () => 0.5

type AnyTransformation = SchemaTransformation.Transformation<any, any>
type Result = { readonly ok: boolean; readonly value: Option.Option<unknown> }

const run = (getter: SchemaGetter.Getter<any, any>, input: Option.Option<unknown>): Result => {
  const exit = Effect.runSyncExit(SchemaGetter.run(getter, input, {}))
  if (exit._tag === "Success") return { ok: true, value: exit.value }
  check(exit.cause.reasons.every((reason) => reason._tag === "Fail"), `a getter throws: ${exit.cause}`)
  return { ok: false, value: Option.none() }
}

const isSame = (a: Option.Option<unknown>, b: Option.Option<unknown>) =>
  Option.isSome(a) && Option.isSome(b)
    ? Object.is(a.value, b.value) || (typeof a.value !== "number" && Equal.equals(a.value, b.value))
    : a._tag === b._tag

const comesBack = (transformation: AnyTransformation, input: Option.Option<unknown>) => {
  const encoded = run(transformation.encode, input)
  check(encoded.ok, `${input} can't be encoded`)
  const decoded = run(transformation.decode, encoded.value)
  check(decoded.ok && isSame(decoded.value, input), `${input} becomes ${encoded.value} and then ${decoded.value}`)
}

type Name =
  | "number"
  | "bigint"
  | "date"
  | "dateMillis"
  | "nanos"
  | "millis"
  | "size"
  | "sizeBigInt"
  | "sizeNumber"
  | "decimal"
  | "utc"
  | "offset"
const table: Record<Name, { readonly via: AnyTransformation; readonly values: () => ReadonlyArray<unknown> }> = {
  number: {
    via: SchemaTransformation.numberFromString,
    values: () => [0, -0, 1.5, -3, 1e21, 5e-324, NaN, Infinity, -Infinity]
  },
  bigint: { via: SchemaTransformation.bigintFromString, values: () => [0n, -5n, 10n ** 25n] },
  date: { via: SchemaTransformation.dateFromString, values: () => [0, -1, 8.64e15, -8.64e15].map((n) => new Date(n)) },
  dateMillis: { via: SchemaTransformation.dateFromMillis, values: () => [0, -1, 8.64e15].map((n) => new Date(n)) },
  nanos: {
    via: SchemaTransformation.durationFromNanos,
    values: () => [Duration.zero, Duration.nanos(-1_500_001n), Duration.days(400)]
  },
  millis: {
    via: SchemaTransformation.durationFromMillis,
    values: () => [Duration.zero, Duration.infinity, Duration.millis(-3), Duration.millis(1.5)]
  },
  size: {
    via: SchemaTransformation.byteSizeFromString,
    values: () => [0n, 1n, 1536n].map((n) => ByteSize.bytes(n as any))
  },
  sizeBigInt: { via: SchemaTransformation.byteSizeFromBigInt, values: () => [ByteSize.bytes(2n as any)] },
  sizeNumber: { via: SchemaTransformation.byteSizeFromNumber, values: () => [ByteSize.bytes(2n as any)] },
  decimal: {
    via: SchemaTransformation.bigDecimalFromString,
    values: () => ["0", "1.5", "-0.001", "1e30", "1e-20", "100"].map((text) => BigDecimal.fromStringUnsafe(text))
  },
  utc: { via: SchemaTransformation.dateTimeUtcFromString, values: () => [0, -1].map((n) => DateTime.makeUnsafe(n)) },
  offset: {
    via: SchemaTransformation.timeZoneOffsetFromNumber,
    values: () => [0, 3_600_000, -1_800_000].map(DateTime.zoneMakeOffset)
  }
}

/** Decoding what a transformation encoded gives the value again. */
export const valuesComeBack = (name: Name) => {
  for (const value of table[name].values()) comesBack(table[name].via, Option.some(value))
  // A missing key stays missing.
  comesBack(table[name].via, Option.none())
}

/**
 * The strings of `durationFromString` "round-trip through the parser" while the milliseconds are a safe integer.
 * Larger ones lose digits, and from 1e21 on the parser rejects them: `repros/bugs/schema-duration-string.ts`.
 */
export const durationsComeBack = (digits: 0 | 1 | 15 | 1500 | 86_400_001, scale: -6 | -3 | 0 | 3, sign: 1 | -1) => {
  const millis = sign * digits * 10 ** scale
  comesBack(SchemaTransformation.durationFromString, Option.some(Duration.millis(millis)))
  comesBack(SchemaTransformation.durationFromString, Option.some(Duration.nanos(BigInt(sign * digits))))
  comesBack(
    SchemaTransformation.durationFromString,
    Option.some(sign === 1 ? Duration.infinity : Duration.negativeInfinity)
  )
}

type Character = "" | "a" | "é" | "😀" | "%" | "+" | "\0" | "\ud83d" | "\udc00"
type Codec = "base64" | "base64Url" | "hex" | "uri"
const codecs: Record<Codec, AnyTransformation> = {
  base64: SchemaTransformation.stringFromBase64String,
  base64Url: SchemaTransformation.stringFromBase64UrlString,
  hex: SchemaTransformation.stringFromHexString,
  uri: SchemaTransformation.stringFromUriComponent
}
/** Well-formed text comes back, and text with half a surrogate pair is rejected instead of changed. */
export const textComesBack = (codec: Codec, a: Character, b: Character) => {
  const text = a + b
  if (!/\p{Surrogate}/u.test(text)) comesBack(codecs[codec], Option.some(text))
  else check(!run(codecs[codec].encode, Option.some(text)).ok, `${codec} encodes half a character`)
}

type Optional = "null" | "undefined" | "nullishNull" | "nullishUndefined" | "key" | "optional"
const optionals: Record<Optional, AnyTransformation> = {
  null: SchemaTransformation.optionFromNullOr(),
  undefined: SchemaTransformation.optionFromUndefinedOr(),
  nullishNull: SchemaTransformation.optionFromNullishOr({ onNoneEncoding: null }),
  nullishUndefined: SchemaTransformation.optionFromNullishOr({ onNoneEncoding: undefined }),
  key: SchemaTransformation.optionFromOptionalKey(),
  optional: SchemaTransformation.optionFromOptional()
}
/** An option comes back, and each way to say that there is no value decodes to `None`. */
export const optionsComeBack = (name: Optional, kind: "zero" | "empty" | "false" | "none") => {
  const value = { zero: 0, empty: "", false: false, none: "none" }[kind]
  comesBack(optionals[name], Option.some(value === "none" ? Option.none() : Option.some(value)))
  const absent: Record<Optional, ReadonlyArray<Option.Option<unknown>>> = {
    null: [Option.some(null)],
    undefined: [Option.some(undefined)],
    nullishNull: [Option.some(null), Option.some(undefined)],
    nullishUndefined: [Option.some(null), Option.some(undefined)],
    key: [Option.none()],
    optional: [Option.none(), Option.some(undefined)]
  }
  for (const input of absent[name]) {
    const decoded = run(optionals[name].decode, input)
    check(decoded.ok && isSame(decoded.value, Option.some(Option.none())), `${input} decodes to ${decoded.value}`)
  }
}

type Word = "a" | "bc" | "d1"
/** "Lowercase snake_case values round-trip when single underscores separate the" words. */
export const namesComeBack = (first: Word, second: Word, third: Word | "") => {
  const camel = [first, second, third].map((word, index) =>
    index === 0 ? word : word.slice(0, 1).toUpperCase() + word.slice(1)
  )
  comesBack(SchemaTransformation.snakeToCamel(), Option.some(camel.join("")))
  const snake = [first, second, third].filter((word) => word !== "").join("_")
  comesBack(SchemaTransformation.snakeToCamel().flip(), Option.some(snake))
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
