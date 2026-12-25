// `Equal.equals` checks "whether two values are deeply structurally equal", "NaN equals NaN" and arrays compare element
// by element. A typed array with a NaN is not equal to its own copy, although the hashes agree, `[NaN]` equals `[NaN]`,
// and views of the same bytes as a `DataView` or an `ArrayBuffer` are equal.
import * as Equal from "effect/Equal"

const self = Float64Array.of(1, Number.NaN)
const that = self.slice()
console.log(`[1, NaN] and its copy: ${Equal.equals([1, Number.NaN], [1, Number.NaN])}`)
console.log(`the ArrayBuffer and its copy: ${Equal.equals(self.buffer, that.buffer)}`)
const actual = Equal.equals(self, that)
console.log(`Float64Array.of(1, NaN) and its copy: ${actual}, expected true`)
process.exitCode = actual ? 0 : 1
