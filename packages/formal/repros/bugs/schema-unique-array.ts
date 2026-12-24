// `Schema.UniqueArray` promises that "the equivalence used to determine uniqueness is the one provided
// by `Schema.toEquivalence(item)`", and SCHEMA.md says the same. It always uses `Equal`, so it accepts
// two items that the equivalence of the item schema calls equal.
import { Schema } from "effect"

const item = Schema.String.pipe(
  Schema.overrideToEquivalence(() => (a, b) => a.toLowerCase() === b.toLowerCase())
)
const equivalent = Schema.toEquivalence(item)("a", "A")
const accepted = Schema.is(Schema.UniqueArray(item))(["a", "A"])
console.log({ equivalent, accepted })
process.exitCode = equivalent && accepted ? 1 : 0
