// tla schema-refines-substitution.tla.ts prints "The configuration file substitutes for Steps with the
// undefined identifier Sample". It should print "No error has been found", as
// tla schema_refines_substitution.tla and the Java TLC do with the same .cfg.
let count = 0

export const add = () => {
  if (count < 4) count += 2
}

/** @refines ./schema_refines_substitution.tla */
export const refinesSpec = () => ({ count })
