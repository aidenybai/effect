// An input with whole nanoseconds next to larger units loses them when a larger unit isn't whole: the sum is taken as
// a double of nanoseconds. Each part alone is exact, and the sum with `Duration.sum` too.
import * as Duration from "effect/Duration"

const nanos = (duration: Duration.Duration) => Duration.toNanosUnsafe(duration)

const object = nanos(Duration.fromInputUnsafe({ days: 105.5, nanoseconds: 1 }))
const pair = nanos(Duration.fromInputUnsafe([9007199.5, 1]))
const expectedObject = nanos(Duration.sum(Duration.days(105.5), Duration.nanos(BigInt(1))))
const expectedPair = nanos(Duration.sum(Duration.seconds(9007199.5), Duration.nanos(BigInt(1))))
console.log(`{ days: 105.5, nanoseconds: 1 }: ${object}, the sum of the parts: ${expectedObject}`)
console.log(`[9007199.5, 1]: ${pair}, the sum of the parts: ${expectedPair}`)
process.exitCode = object === expectedObject && pair === expectedPair ? 0 : 1
