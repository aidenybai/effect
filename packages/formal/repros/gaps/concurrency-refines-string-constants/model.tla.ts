// `tla model.tla.ts` prints "Attempted to apply function ... to argument "}", which is not in the
// domain of the function". It should pass: Spec.cfg has Names = {"a", "b"}, and `tla Spec.tla` checks it.
let name = "a"

export const flip = () => {
  name = "b"
}

/** @refines ./Spec.tla */
export const refinesSpec = () => ({ name })
