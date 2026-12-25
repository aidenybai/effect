// @heap 10000
// @mutant internal/schema/toEquivalence.ts :: return equivalence(a, b) => return true
import * as Equal from "effect/Equal"
import * as Schema from "effect/Schema"
import { check } from "../../src/World.ts"
import { build, inputs, type Leaf, leaves, type Shape, show } from "./schemas.ts"

// Equal hashes some values by a random number, which tla-ts can't read. One hash for them all changes no result.
Math.random = () => 0.5

type Decoded = { readonly input: unknown; readonly value: any }

const decodeAll = (schema: Schema.Codec<any, any>, shape: Shape): ReadonlyArray<Decoded> =>
  inputs(shape).flatMap((input) => {
    const result = Schema.decodeUnknownOption(schema)(input)
    return result._tag === "Some" ? [{ input, value: result.value }] : []
  })

// A key of the first two shapes has two readings: of the field and of the record, or of the own key and of the prototype.
type Lawful = Exclude<Shape, "structRest" | "proto">

/** An encoded value decodes to the value, and what a decoder returns is of the type. */
export const roundTrips = (
  shape: Lawful,
  first: Exclude<Leaf, "unknown">,
  second: "min2" | "struct" | "fromString"
) => {
  const schema = build(shape, first, second)
  const equivalence = Schema.toEquivalence(schema)
  // Two members that accept one value make a union ambiguous: it may decode or encode by the other one.
  const isAmbiguous = (value: unknown) =>
    (shape === "anyOf" || shape === "oneOf") && Schema.is(leaves[first]())(value) && Schema.is(leaves[second]())(value)
  const decoded = decodeAll(schema, shape).filter(({ value }) => !isAmbiguous(value))
  for (const { value } of decoded) {
    check(Schema.is(schema)(value), `is rejects the decoded ${show(value)}`)
    const encoded = Schema.encodeUnknownSync(schema)(value)
    const again = Schema.decodeUnknownSync(schema)(encoded)
    check(Equal.equals(value, again), `${show(value)} becomes ${show(encoded)} and then ${show(again)}`)
    check(
      show(Schema.encodeUnknownSync(schema)(again)) === show(encoded),
      `the encoding of ${show(value)} isn't stable`
    )
    for (const other of decoded) {
      check(
        equivalence(value, other.value) === Equal.equals(value, other.value),
        `the equivalence of ${show(value)} and ${show(other.value)} differs from Equal`
      )
    }
  }
}
/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
