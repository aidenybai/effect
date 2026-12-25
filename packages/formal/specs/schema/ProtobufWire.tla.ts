// @heap 10000
// @mutant protobuf/ProtobufReader.ts :: if (p + 10 > this.limit) return this.varint64Checked() => if (p > this.limit) return this.varint64Checked()
// @mutant protobuf/ProtobufWriter.ts :: buf.copyWithin(start + size, start + 1, this.pos) => buf.copyWithin(start + size, start, this.pos)
// @mutant protobuf/ProtobufWriter.ts :: const sign = (hi | 0) >> 31 => const sign = 0
// @mutant protobuf/ProtobufReader.ts :: return this.fixed32() * TWO_32 + lo => return this.sfixed32() * TWO_32 + lo
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that decode.
import "./utf8.ts"
import * as ProtobufReader from "effect/protobuf/ProtobufReader"
import * as ProtobufWriter from "effect/protobuf/ProtobufWriter"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"
import { show } from "./schemas.ts"

type Narrow = "uint32" | "int32" | "sint32" | "fixed32" | "sfixed32"
type Wide = "uint64" | "int64" | "sint64" | "fixed64" | "sfixed64"
type Float = "float" | "double"
/** The distance to a power of two. */
type Offset = -1 | 0 | 1

const isSigned = (type: Narrow | Wide) => type.startsWith("s") || type.startsWith("int")
type Reader = ProtobufReader.ProtobufReader
const readers: Record<Narrow | Wide | Float, (reader: Reader) => number | bigint> = {
  uint32: (reader) => reader.uint32(),
  int32: (reader) => reader.int32(),
  sint32: (reader) => reader.sint32(),
  fixed32: (reader) => reader.fixed32(),
  sfixed32: (reader) => reader.sfixed32(),
  uint64: (reader) => reader.uint64(),
  int64: (reader) => reader.int64(),
  sint64: (reader) => reader.sint64(),
  fixed64: (reader) => reader.fixed64(),
  sfixed64: (reader) => reader.sfixed64(),
  float: (reader) => reader.float(),
  double: (reader) => reader.double()
}
const numberReaders: Record<Wide, (reader: Reader) => number> = {
  uint64: (reader) => reader.uint64Number(),
  int64: (reader) => reader.int64Number(),
  sint64: (reader) => reader.sint64Number(),
  fixed64: (reader) => reader.fixed64Number(),
  sfixed64: (reader) => reader.sfixed64Number()
}
type Writer = ProtobufWriter.ProtobufWriter
const writers: Record<Narrow | Wide | Float | "string", (writer: Writer, value: any) => Writer> = {
  uint32: (writer, value) => writer.uint32(value),
  int32: (writer, value) => writer.int32(value),
  sint32: (writer, value) => writer.sint32(value),
  fixed32: (writer, value) => writer.fixed32(value),
  sfixed32: (writer, value) => writer.sfixed32(value),
  uint64: (writer, value) => writer.uint64(value),
  int64: (writer, value) => writer.int64(value),
  sint64: (writer, value) => writer.sint64(value),
  fixed64: (writer, value) => writer.fixed64(value),
  sfixed64: (writer, value) => writer.sfixed64(value),
  float: (writer, value) => writer.float(value),
  double: (writer, value) => writer.double(value),
  string: (writer, value) => writer.string(value)
}

/** The values around plus and minus each power of two that the type has: every length of a varint. */
const integers = (type: Narrow | Wide, offset: Offset): ReadonlyArray<bigint> => {
  const bits = type.endsWith("64") ? 64 : 32
  const [minimum, maximum] = isSigned(type)
    ? [-(2n ** BigInt(bits - 1)), 2n ** BigInt(bits - 1) - 1n]
    : [0n, 2n ** BigInt(bits) - 1n]
  return Array.from({ length: bits + 1 }, (_, power) => 2n ** BigInt(power) + BigInt(offset))
    .flatMap((value) => [value, -value])
    .filter((value) => minimum <= value && value <= maximum)
}

/** Bytes after the value select the reader's fast path, and their absence the careful one. */
const readBack = <A>(
  write: (writer: ProtobufWriter.ProtobufWriter) => unknown,
  read: (reader: ProtobufReader.ProtobufReader) => A,
  isSame: (value: A) => boolean
) => {
  const alone = ProtobufWriter.make()
  write(alone)
  const bytes = alone.finish()
  const followed = new Uint8Array(bytes.length + 12).fill(0xff)
  followed.set(bytes)
  for (const input of [bytes, followed]) {
    const reader = ProtobufReader.make(input)
    check(isSame(read(reader)), "the reader gives another value")
    check(reader.offset === bytes.length, "the reader stops at another byte")
  }
  for (let length = 0; length < bytes.length; length++) {
    // The middle of a long text is like its start.
    if (length > 12 && length < bytes.length - 1) continue
    const cut = Result.try({
      try: () => read(ProtobufReader.make(bytes.slice(0, length))),
      catch: (error) => error
    })
    check(
      Result.isFailure(cut) && cut.failure instanceof ProtobufReader.ProtobufReaderError,
      "a cut value doesn't fail with a ProtobufReaderError"
    )
  }
}

export const narrowIntegersRoundTrip = (type: Narrow, offset: Offset) => {
  for (const value of integers(type, offset)) {
    const number = Number(value)
    readBack((writer) => writers[type](writer, number), readers[type], (read) => read === number)
  }
}

export const wideIntegersRoundTrip = (type: Wide, offset: Offset, from: "bigint" | "string") => {
  for (const value of integers(type, offset)) {
    readBack(
      (writer) => writers[type](writer, from === "string" ? String(value) : value),
      readers[type],
      (read) => read === value
    )
  }
}

/** The readers and writers of numbers agree with those of bigints, up to the rounding of `Number`. */
export const wideNumbersAgree = (type: Wide, offset: Offset) => {
  for (const value of integers(type, offset)) {
    readBack((writer) => writers[type](writer, value), numberReaders[type], (read) => read === Number(value))
    if (!Number.isSafeInteger(Number(value))) continue
    readBack((writer) => writers[type](writer, Number(value)), readers[type], (read) => read === value)
  }
}

export const floatsRoundTrip = (type: Float) => {
  for (const value of [0, -0, 1.5, -2, 0.1, NaN, Infinity, -Infinity, 1e-45, 3.4e38, 5e-324]) {
    const expected = type === "float" ? Math.fround(value) : value
    readBack((writer) => writers[type](writer, value), readers[type], (read) => Object.is(read, expected))
  }
}

type Text = "" | "a" | "é" | "€" | "😀" | "\0"

/** The lengths around 32, where the writer changes its encoder, and 128, where the length takes a second byte. */
export const textRoundTrips = (a: Text, b: Text) => {
  for (const count of [1, 16, 17, 33, 64]) {
    const text = (a + b).repeat(count)
    readBack((writer) => writer.string(text), (reader) => reader.string(), (read) => read === text)
    const bytes = new TextEncoder().encode(text)
    readBack(
      (writer) => writer.bytes(bytes),
      (reader) => reader.bytes(),
      (read) => show([...read]) === show([...bytes])
    )
  }
}

/** `skip` leaves the reader where reading the field does. */
export const skipIsRead = (field: 1 | 15 | 16, first: Narrow | Wide | Float | "string", offset: Offset) => {
  const types = { fixed32: 5, sfixed32: 5, float: 5, fixed64: 1, sfixed64: 1, double: 1, string: 2 } as Record<
    string,
    any
  >
  const writer = ProtobufWriter.make()
  const value = first === "string" ? "a€" : 300 + offset
  writers[first](writer.tag(field, types[first] ?? 0), value)
  writers[first](writer.tag(field, 3).tag(2, types[first] ?? 0), value)
  writer.tag(field, 4).tag(1, 0).uint32(7)
  const reader = ProtobufReader.make(writer.finish())
  const tag = reader.tag()
  check(ProtobufReader.fieldNumber(tag) === field && ProtobufReader.wireType(tag) === (types[first] ?? 0), "the tag")
  reader.skip(tag)
  reader.skip(reader.tag())
  check(reader.tag() === 8 && reader.uint32() === 7 && reader.isDone(), "skip stops at another byte")
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
