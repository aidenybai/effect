// @heap 10000
// @mutant protobuf/internal/binary.ts :: current?._tag === field.name ? current.value : undefined => undefined
// @mutant protobuf/internal/binary.ts :: actual === WireType.Len && entry?.packed === true => false
// @mutant protobuf/internal/binary.ts :: target[unknownFields] = Bytes.concat(unknown) => target[unknownFields] = unknown[0]
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that decode.
import "./utf8.ts"
import * as ProtobufDescriptor from "effect/protobuf/ProtobufDescriptor"
import * as ProtobufMessage from "effect/protobuf/ProtobufMessage"
import * as ProtobufWriter from "effect/protobuf/ProtobufWriter"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"
import { show } from "./schemas.ts"

const int32 = 5
const string = 9
const optional = { label: 1 } as const
const files = {
  name: "law.proto",
  package: "law",
  syntax: "proto3",
  message_type: [
    { name: "Point", field: [{ name: "x", number: 1, type: int32, ...optional }] },
    {
      name: "Shape",
      field: [
        { name: "name", number: 1, type: string, ...optional },
        { name: "origin", number: 2, type: 11, type_name: ".law.Point", ...optional },
        { name: "ids", number: 3, type: int32, label: 3 },
        { name: "label", number: 4, type: string, oneof_index: 0, ...optional },
        { name: "center", number: 5, type: 11, type_name: ".law.Point", oneof_index: 0, ...optional },
        { name: "counts", number: 6, type: 11, type_name: ".law.Shape.CountsEntry", label: 3 }
      ],
      oneof_decl: [{ name: "kind" }],
      nested_type: [{
        name: "CountsEntry",
        field: [
          { name: "key", number: 1, type: string, ...optional },
          { name: "value", number: 2, type: int32, ...optional }
        ],
        options: { map_entry: true }
      }]
    },
    { name: "Empty" }
  ]
} as unknown as ProtobufDescriptor.FileDescriptorProto
const registry = Result.getOrThrow(ProtobufDescriptor.make([files]))
const shape = registry.getMessage("law.Shape")!
const empty = registry.getMessage("law.Empty")!

type Name = "missing" | "" | "a€"
type Point = "missing" | "empty" | "x"
type Ids = "missing" | "one" | "two"
type Kind = "missing" | "label" | "empty" | "x"
type Counts = "missing" | "a" | "both"

const points = { missing: undefined, empty: {}, x: { x: 300 } }
const makeShape = (name: Name, origin: Point, ids: Ids, kind: Kind, counts: Counts): Record<string, any> => ({
  name: name === "missing" ? undefined : name,
  origin: points[origin],
  ids: { missing: undefined, one: [0], two: [-1, 300] }[ids],
  kind: kind === "missing"
    ? undefined
    : kind === "label"
    ? { _tag: "label", value: "" }
    : { _tag: "center", value: points[kind] },
  counts: { missing: undefined, a: { a: 1 }, both: { a: 0, b: 2 } }[counts]
})

/** The value with the zero values that a field without presence always has. */
const complete = (value: Record<string, any>) => {
  const point = (value: any) => value && { x: value.x ?? 0 }
  return {
    name: value.name ?? "",
    origin: point(value.origin),
    ids: value.ids ?? [],
    kind: value.kind?._tag === "center" ? { _tag: "center", value: point(value.kind.value) } : value.kind,
    counts: value.counts ?? {}
  }
}

const sorted = (value: any): any =>
  typeof value !== "object" || value === null || Array.isArray(value) ? value : Object.fromEntries(
    Object.keys(value).filter((key) => value[key] !== undefined).sort().map((key) => [key, sorted(value[key])])
  )
const isSame = (actual: Result.Result<object, unknown>, expected: object) =>
  Result.isSuccess(actual) && show(sorted(actual.success)) === show(sorted(expected))

const encode = (value: object) => Result.getOrThrow(ProtobufMessage.encode(shape)(value))
const decode = ProtobufMessage.decode(shape)

export const messagesRoundTrip = (name: Name, origin: Point, ids: Ids, kind: Kind, counts: Counts) => {
  const value = makeShape(name, origin, ids, kind, counts)
  const bytes = encode(value)
  const decoded = decode(bytes)
  check(isSame(decoded, complete(value)), "decoding gives another value")
  const again = encode(Result.getOrThrow(decoded))
  check(show([...again]) === show([...bytes]), "encoding the decoded value gives other bytes")
  // A reader that knows none of the fields hands them on.
  const unknown = Result.getOrThrow(ProtobufMessage.decode(empty)(bytes))
  const forwarded = Result.getOrThrow(ProtobufMessage.encode(empty)(unknown))
  check(show([...forwarded]) === show([...bytes]), "unknown fields are lost")
  for (let length = 0; length < bytes.length; length++) {
    // It returns a Result for each prefix, and a prefix that decodes encodes again.
    const cut = decode(bytes.slice(0, length))
    if (Result.isSuccess(cut)) encode(cut.success)
  }
}

/** The rule of the protobuf encoding: joining two messages merges them. */
export const joiningMerges = (first: Name, second: Name, origin: Point, ids: Ids, left: Kind, right: Kind) => {
  const a = makeShape(first, "x", "one", left, "a")
  const b = makeShape(second, origin, ids, right, "both")
  const bytes = new Uint8Array([...encode(a), ...encode(b)])
  const [x, y] = [complete(a), complete(b)]
  const expected = {
    name: y.name === "" ? x.name : y.name,
    origin: { x: y.origin?.x || x.origin.x },
    ids: [...x.ids, ...y.ids],
    kind: y.kind === undefined
      ? x.kind
      : y.kind._tag === "center" && x.kind?._tag === "center"
      ? { _tag: "center", value: { x: y.kind.value.x || x.kind.value.x } }
      : y.kind,
    counts: { ...x.counts, ...y.counts }
  }
  check(isSame(decode(bytes), expected), "the messages aren't merged")
}

/** A reader accepts a list packed and unpacked, in any mix. */
export const packedIsUnpacked = (first: Ids, second: Ids, isPacked: boolean, isPackedToo: boolean) => {
  const writer = ProtobufWriter.make()
  const lists = [{ ids: makeShape("", "empty", first, "missing", "a").ids ?? [], isPacked }, {
    ids: makeShape("", "empty", second, "missing", "a").ids ?? [],
    isPacked: isPackedToo
  }]
  for (const list of lists) {
    if (list.isPacked) {
      const packed = ProtobufWriter.make()
      for (const id of list.ids) packed.int32(id)
      writer.tag(3, 2).bytes(packed.finish())
    } else {
      for (const id of list.ids) writer.tag(3, 0).int32(id)
    }
  }
  const expected = complete({ ids: lists.flatMap((list) => list.ids) })
  check(isSame(decode(writer.finish()), expected), "the list differs")
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
