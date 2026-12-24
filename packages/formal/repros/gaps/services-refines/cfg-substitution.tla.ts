// `tla cfg-substitution.tla.ts` prints "substitutes for Limit with the undefined identifier Two" and should print "No error has been found".
// `tla CfgSubstitution.tla` and Java TLC resolve `Limit <- Two` from the same cfg.
let n = 0

export const step = () => {
  if (n < 2) n++
}

/** @refines ./CfgSubstitution.tla */
export const refines = () => ({ n })
