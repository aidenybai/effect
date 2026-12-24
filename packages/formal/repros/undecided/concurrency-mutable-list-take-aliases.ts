// `appendAllUnsafe` without `mutable` leaves the array to the caller. `takeN`
// then returns that very array when it takes all of it, so a change to the
// result changes the array of the caller. The docs of `takeN` mention "zero-copy
// optimizations", and don't say who owns the result.
import * as MutableList from "effect/MutableList"

const input = [3, 1, 2]
const list = MutableList.make<number>()
MutableList.appendAllUnsafe(list, input)
MutableList.takeN(list, 3).sort()

console.log("the array of the caller, after the result was sorted:", input)
process.exitCode = input[0] === 3 ? 0 : 1
