// `tla model.tla.ts` prints "Attempted to check equality of integer 0 with non-integer". It should
// pass: `tla Spec.tla` does, and so does a model that doesn't import Effect. The number in `None = 0` of
// Spec.cfg and the ones in `Values = {1, 2}` seem to get different representations.
import * as Effect from "effect/Effect"

let value = 0
export const set = () => {
  if (value === 0) value = 1
}

/** @refines ./Spec.tla */
export const refinesSpec = () => ({ value })

export const usesEffect = () => Effect.isEffect(Effect.void)
