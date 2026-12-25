// tla data-derived-constant.tla.ts says "The configuration file substitutes for Steps with the undefined identifier
// NegativeSteps". It should pass: `tla check` and Java TLC take the same DerivedConstant.cfg.
let count = 0

export const decrement = () => {
  if (count > -3) count--
}

/** @refines ./data-specs/DerivedConstant.tla */
export const refinesDerivedConstant = () => ({ count })
