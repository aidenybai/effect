// tla stm-refines-string-constant.tla.ts prints `Attempted to apply function: ... to argument "e", which is not in
// the domain of the function`. It should pass: the .cfg gives a constant a string, and the spec alone checks.
const store = { x: 0 }

export const set = (value: 0 | 1) => {
  store.x = value
}

/** @refines ./stm_string_constant.tla Spec */
export const refinesStore = () => ({ store: { x: store.x } })
