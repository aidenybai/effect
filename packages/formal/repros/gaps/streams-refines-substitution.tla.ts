// tla streams-refines-substitution.tla.ts prints "The configuration file substitutes for Limit with the
// undefined identifier LimitValue". It should pass: `tla streams_refines_substitution.tla` takes the
// same configuration, because the module that declares Limit defines LimitValue too.
let count = 0

export const add = () => {
  if (count < 1) count += 1
}

/** @refines ./streams_refines_substitution.tla */
export const refines = () => ({ count })
