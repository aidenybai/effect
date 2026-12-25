// @heap 10000
// @mutant JsonPatch.ts :: patches.push({ op: "remove", path: keyPath }) => void 0
// @mutant internal/schema/fromRepresentation.ts :: return element.isOptional ? Schema.optionalKey(schema) : schema => return schema
// @mutant SchemaIssue.ts :: [...path, ...issue.path], leafHook, checkHook, messageOverride) => [...issue.path, ...path, 0], leafHook, checkHook, messageOverride)
import * as Equal from "effect/Equal"
import * as Option from "effect/Option"
import * as Schema from "effect/Schema"
import * as SchemaRepresentation from "effect/SchemaRepresentation"
import { check } from "../../src/World.ts"
import { attempt, build, inputs, type Leaf, leaves, type Shape, show } from "./schemas.ts"

// Equal hashes some values by a random number, which tla-ts can't read. One hash for them all changes no result.
Math.random = () => 0.5

type Known = Exclude<Leaf, "unknown">

const decodeAll = (schema: Schema.Codec<any, any>, shape: Shape, first: Leaf, second: Leaf): ReadonlyArray<any> => {
  // Two members that accept one value make a union ambiguous: it may decode or encode by the other one.
  const isUnion = shape === "anyOf" || shape === "oneOf"
  const isAmbiguous = (value: unknown) =>
    isUnion && Schema.is(leaves[first]())(value) && Schema.is(leaves[second]())(value)
  return inputs(shape).flatMap((input) => {
    const result = Schema.decodeUnknownOption(schema)(input)
    return Option.isSome(result) && !isAmbiguous(result.value) ? [result.value] : []
  })
}

const hasStringLeaves = (value: unknown): boolean =>
  typeof value === "object" && value !== null
    ? Object.values(value).every(hasStringLeaves)
    : value === undefined || typeof value === "string"

/** A value goes through JSON text, and through a tree of strings, and comes back. */
export const canonicalCodecsRoundTrip = (
  shape: Exclude<Shape, "structRest" | "proto">,
  first: Known,
  second: "struct"
) => {
  const schema = build(shape, first, second)
  const json = Schema.toCodecJson(schema)
  const tree = Schema.toCodecStringTree(schema)
  for (const value of decodeAll(schema, shape, first, second)) {
    const text = JSON.stringify(Schema.encodeUnknownSync(json)(value))
    const again = Schema.decodeUnknownSync(json)(text === undefined ? undefined : JSON.parse(text))
    check(Equal.equals(again, value), `${show(value)} becomes ${text} and then ${show(again)}`)
    // A tree of strings has one text for the number 1 and the string "1", which this enum both has.
    if (first === "enum") continue
    const strings = Schema.encodeUnknownSync(tree)(value)
    check(hasStringLeaves(strings), `${show(strings)} has a leaf that isn't a string`)
    const grown = Schema.decodeUnknownSync(tree)(strings)
    check(Equal.equals(grown, value), `${show(value)} becomes ${show(strings)} and then ${show(grown)}`)
  }
}

/** The optic of a schema loses nothing, and a patch turns the old value into the new one. */
export const opticAndPatch = (shape: Exclude<Shape, "structRest" | "proto">, first: Known, second: "struct") => {
  const schema = build(shape, first, second)
  const iso = Schema.toIso(schema)
  const differ = Schema.toDifferJsonPatch(schema)
  const values = decodeAll(schema, shape, first, second)
  for (const value of values) {
    check(Equal.equals(iso.set(iso.get(value)), value), `the optic changes ${show(value)}`)
    for (const other of values) {
      const patched = differ.patch(value, differ.diff(value, other))
      check(Equal.equals(patched, other), `the patch of ${show(value)} to ${show(other)} gives ${show(patched)}`)
    }
  }
}

/** A schema that went through the JSON text of its representation decides like the original. */
export const representationsRoundTrip = (
  shape: Exclude<Shape, "checked" | "class" | "suspend">,
  first: Leaf,
  side: "type" | "encoded"
) => {
  const schema: Schema.Top = build(shape, first, "min2")
  const original = side === "type" ? Schema.toType(schema) : Schema.toEncoded(schema)
  const text = JSON.stringify(SchemaRepresentation.toJson(Schema.toRepresentation(original)))
  const document = SchemaRepresentation.fromJson(JSON.parse(text))
  const restored = SchemaRepresentation.fromRepresentation(document, {
    revivers: [SchemaRepresentation.isMinLengthReviver, SchemaRepresentation.isFiniteReviver]
  })
  for (const input of inputs(shape)) {
    const expected = attempt(() => Schema.decodeUnknownSync(original as any)(input))
    const actual = attempt(() => Schema.decodeUnknownSync(restored as any)(input))
    check(actual === expected, `${show(input)} gives ${actual}, not ${expected}`)
  }
}

/** The Standard Schema interface gives the value, or issues whose paths are in the input or are missing keys. */
export const standardSchemaAgrees = (shape: Shape, first: Leaf, second: "min2") => {
  const schema = build(shape, first, second)
  const standard = Schema.toStandardSchemaV1(schema)["~standard"]
  for (const input of inputs(shape)) {
    const expected = Schema.decodeUnknownOption(schema)(input)
    const result = standard.validate(input) as { readonly value?: unknown; readonly issues?: ReadonlyArray<any> }
    if (Option.isSome(expected)) {
      check(result.issues === undefined && show(result.value) === show(expected.value), `${show(input)} differs`)
    } else {
      check(result.issues !== undefined && result.issues.length > 0, `${show(input)} has no issue`)
      for (const issue of result.issues!) {
        check(
          typeof issue.message === "string" && issue.message !== "",
          `${show(input)} has an issue without a message`
        )
        const parent = (issue.path ?? []).slice(0, -1).reduce((value: any, key: any) => value?.[key], input)
        check(
          typeof parent === "object" || (issue.path ?? []).length === 0,
          `${show(input)} has no ${show(issue.path)}`
        )
      }
    }
  }
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
