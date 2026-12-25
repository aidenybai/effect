// `tla collections-refines-substitution.tla.ts` stops with "The configuration file substitutes for Limit with the
// undefined identifier Two". It should pass: the spec defines Two, and `tla collections_refines_substitution.tla` passes.
let count = 0
export const flip = () => {
  count = 1 - count
}

/** @refines ./collections_refines_substitution.tla */
export const refines = () => ({ count })
