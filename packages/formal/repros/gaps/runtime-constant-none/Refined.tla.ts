// `tla repros/gaps/runtime-constant-none/Refined.tla.ts` prints "Attempted to check equality of integer 0 with
// non-integer: [type |-> "number", ...]" and should print "No error has been found". The refined module
// has a constant named None, which seems to replace a definition of the runtime with the same name.
// With another name for the constant the check passes.
import * as Effect from "effect/Effect"

const two = Effect.runSync(Effect.succeed(2))
let last = 0

export const go = () => {
  last = two
}

export const keepsNumber = () => last === 0 || last === 2

/** @refines ./Refined.tla */
export const refines = () => ({ value: 0 })
