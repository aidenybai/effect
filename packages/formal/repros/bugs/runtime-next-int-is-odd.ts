// `Random.nextInt` promises an integer between `Number.MIN_SAFE_INTEGER` and `Number.MAX_SAFE_INTEGER`,
// "across the full safe-integer range". It never returns an even one: the width of the range, 2^54 - 1,
// rounds to 2^54, a draw has 53 bits, so their product is even, and `MIN_SAFE_INTEGER` is odd.
import * as Effect from "effect/Effect"
import * as Random from "effect/Random"

const draws = Array.from({ length: 10_000 }, () => Random.nextInt)
const count = (values: ReadonlyArray<number>) => values.filter((value) => value % 2 === 0).length
const live = count(Effect.runSync(Effect.all(draws)))
const seeded = count(Effect.runSync(Random.withSeed(Effect.all(draws), "seed")))
console.log(`${live} even of 10000 draws, ${seeded} with a seed: expected about 5000`)
process.exitCode = live > 0 && seeded > 0 ? 0 : 1
