// @heap 10000
// @mutant encoding/SchemaBinary.ts :: values.length = length => values.length
// @mutant encoding/SchemaBinary.ts :: headerLen + frameLen > buffered => headerLen + frameLen >= buffered
// @mutant encoding/SchemaBinary.ts :: const remaining = chunk.length - start => const remaining = chunk.length - start - 1
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that decode.
import "./utf8.ts"
import * as SchemaBinary from "effect/encoding/SchemaBinary"
import * as Equal from "effect/Equal"
import * as Option from "effect/Option"
import * as Schema from "effect/Schema"
import { check } from "../../src/World.ts"
import { build, inputs, type Leaf, leaves, type Shape, show } from "./schemas.ts"

// Equal hashes some values by a random number, which tla-ts can't read. One hash for them all changes no result.
Math.random = () => 0.5

type Known = Exclude<Leaf, "unknown">

const decodeAll = (schema: Schema.Codec<any, any>, shape: Shape, first: Leaf, second: Leaf): ReadonlyArray<any> => {
  // Two members that accept one value make a union ambiguous: it may decode or encode by the other one.
  const isUnion = shape === "anyOf" || shape === "oneOf"
  return inputs(shape).flatMap((input) => {
    const result = Schema.decodeUnknownOption(schema)(input)
    if (Option.isNone(result)) return []
    const isAmbiguous = isUnion && Schema.is(leaves[first]())(result.value) && Schema.is(leaves[second]())(result.value)
    return isAmbiguous ? [] : [result.value]
  })
}

const join = (frames: ReadonlyArray<Uint8Array>) => new Uint8Array(frames.flatMap((frame) => [...frame]))

/** A frame holds its value, and a parser gives the values of joined frames however the bytes are cut. */
export const framesRoundTrip = (
  shape: Exclude<Shape, "structRest" | "proto">,
  first: Known,
  mode: "default" | "fingerprint" | "dictionary"
) => {
  const second = "struct"
  // toCodec throws for a union whose members look alike, "union members are not uniquely identifiable".
  if ((shape === "anyOf" || shape === "oneOf") && (first === second || first === "pair")) return
  const schema = build(shape, first, second)
  const options = { fingerprint: mode === "fingerprint", dictionary: mode === "dictionary" }
  const codec = SchemaBinary.toCodec(schema, options)
  const values = decodeAll(schema, shape, first, second)
  const frames = values.map((value) => {
    const bytes = Uint8Array.from(Schema.encodeUnknownSync(codec)(value) as Uint8Array)
    const again = Schema.decodeUnknownSync(codec)(bytes)
    check(Equal.equals(again, value), `${show(value)} comes back as ${show(again)}`)
    return bytes
  })
  let stream = join(frames)
  if (mode === "dictionary") {
    // Only a schema that the binary layer validates on its own has a dictionary, and the others throw.
    try {
      const encoder = SchemaBinary.encoder(schema, options)
      stream = join(values.map((value) => Uint8Array.from(encoder.encode(value))))
      const many = Uint8Array.from(SchemaBinary.encoder(schema, options).encodeMany(values))
      check(Equal.equals(SchemaBinary.parser(schema, options).feedSync(many), values), "encodeMany loses a value")
    } catch (error) {
      if (!String(error).includes("dictionary needs a schema")) throw error
      return
    }
  }
  for (const width of [1, 2, 3, 7, stream.length]) {
    const parser = SchemaBinary.parser(schema, options)
    const received: Array<unknown> = []
    for (let from = 0; from < stream.length; from += width) {
      received.push(...parser.feedSync(stream.slice(from, from + width)))
    }
    parser.endSync()
    check(Equal.equals(received, values), `chunks of ${width} give ${show(received)}`)
  }
  if (stream.length === 0) return
  const parser = SchemaBinary.parser(schema, options)
  parser.feedSync(stream.slice(0, -1))
  const end = attemptEnd(parser)
  check(end === "fails", "a parser ends inside a frame")
}

const attemptEnd = (parser: SchemaBinary.Parser<unknown>) => {
  try {
    parser.endSync()
    return "ends"
  } catch {
    return "fails"
  }
}

type Fields = "a" | "ab" | "ba" | "abc" | "cb"
const fields = {
  a: Schema.optionalKey(Schema.String),
  b: Schema.optionalKey(Schema.Array(Schema.Finite)),
  c: Schema.optionalKey(Schema.Struct({ d: Schema.String }))
}
const version = (names: Fields) =>
  Schema.Struct(
    Object.fromEntries([...names].map((name) => [name, fields[name as keyof typeof fields]]))
  ) as Schema.Codec<any, any>

/** The default mode "supports compatible schema evolution": a reader gets the fields that both versions have. */
export const versionsReadEachOther = (writer: Fields, reader: Fields) => {
  const [from, to] = [SchemaBinary.toCodec(version(writer)), SchemaBinary.toCodec(version(reader))]
  for (const value of [{}, { a: "é" }, { b: [1, -2.5] }, { c: { d: "" } }, { a: "x", b: [], c: { d: "y" } }]) {
    const pick = (names: string) => Object.fromEntries(Object.entries(value).filter(([key]) => names.includes(key)))
    const bytes = Schema.encodeUnknownSync(from)(pick(writer)) as Uint8Array
    const expected = pick([...writer].filter((name) => reader.includes(name)).join(""))
    const actual = Schema.decodeUnknownSync(to)(Uint8Array.from(bytes))
    check(Equal.equals(actual, expected), `${show(value)} is read as ${show(actual)}`)
  }
}

const Line = Schema.Struct({ text: Schema.String, count: Schema.Number })

/** Frames that fail to encode are never sent, so they leave the dictionary as it was. `Dictionary.tla` proves it. */
export const failedFramesLeaveNoTrace = (kinds: "few" | "limit" | "many", failAt: 0 | 1 | 2 | 3, together: boolean) => {
  const distinct = { few: 2, limit: 70, many: 520 }[kinds]
  const encoder = SchemaBinary.encoder(Line, { dictionary: true })
  const parser = SchemaBinary.parser(Line, { dictionary: true })
  const names = ["x", ...Array.from({ length: distinct }, (_, index) => `s${index}`), "s0", "x", "y", "y"]
  // A string that comes back early starts the references, and otherwise the writer gives up at 64 strings.
  if (kinds === "many") names.unshift("x")
  const attempt = (value: unknown) => {
    try {
      return together ? encoder.encodeMany([{ text: "z", count: 0 }, value]) : encoder.encode(value)
    } catch {
      return undefined
    }
  }
  names.forEach((text, index) => {
    if (index === failAt || index === names.length - 1 - failAt) {
      check(attempt({ text, count: "bad" }) === undefined, "a bad value is sent")
      check(attempt({ text: "only here", count: "bad" }) === undefined, "a bad value is sent")
    }
    const received = parser.feedSync(Uint8Array.from(encoder.encode({ text, count: index })))
    check(Equal.equals(received, [{ text, count: index }]), `${text} is read as ${show(received)}`)
  })
}

/** Any change of a frame gives a value of the schema or a SchemaError, and never another failure. */
export const damagedFramesFailCleanly = (
  shape: "struct" | "tuple" | "record" | "tagged",
  byte: 0 | 1 | 127 | 128 | 255
) => {
  const schema = build(shape, "string", "struct")
  const codec = SchemaBinary.toCodec(schema)
  for (const value of decodeAll(schema, shape, "string", "struct").slice(0, 3)) {
    const bytes = Uint8Array.from(Schema.encodeUnknownSync(codec)(value) as Uint8Array)
    for (let index = 0; index < bytes.length; index++) {
      const damaged = bytes.slice()
      damaged[index] = byte
      const result = Schema.decodeUnknownExit(codec)(damaged)
      if (result._tag === "Success") check(Schema.is(schema)(result.value), "a value of another type")
      else check(result.cause.reasons.every((reason) => reason._tag === "Fail"), "a damaged frame throws")
    }
  }
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
