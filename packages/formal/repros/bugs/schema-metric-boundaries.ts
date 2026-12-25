// `Metric.linearBoundaries` promises that it "generates `count - 1` candidate boundaries" and appends `Infinity`.
// With a `count` of 1 there is a candidate too many: it returns `[10, Infinity]` instead of `[Infinity]`, so a
// histogram gets two buckets where one was asked for. `exponentialBoundaries` does the same.
import { Metric } from "effect"

const linear = Metric.linearBoundaries({ start: 10, width: 20, count: 1 })
const two = Metric.linearBoundaries({ start: 10, width: 20, count: 2 })
console.log(`count 1 gives [${linear}], and count 2 gives [${two}]`)
process.exit(linear.length === 1 ? 0 : 1)
