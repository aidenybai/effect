// `tla model.tla.ts` prints "@refines target ./Contract.tla declares no VARIABLES to map to". It should
// pass: Contract gets `count` and `Spec` from EXTENDS Base, and `tla Contract.tla` checks it.
let count = 0

export const step = () => {
  if (count < 2) count++
}

/** @refines ./Contract.tla */
export const refines = () => ({ count })
