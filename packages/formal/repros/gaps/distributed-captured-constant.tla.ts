// tla distributed-captured-constant.tla.ts stops with "Attempted to check equality of integer 0 with non-integer". It
// should pass with 2 states: the constant None of the abstract spec is 0 in its .cfg, but tla-ts reads a value of the
// checked program instead. It passes when the constant has another name.
import * as Effect from "effect/Effect"
let holder = 0
export const take = () => {
  holder = Effect.runSync(Effect.succeed(1))
}
/** @refines ./distributed_CapturedConstant.tla */
export const refinesIt = () => ({ holder })
