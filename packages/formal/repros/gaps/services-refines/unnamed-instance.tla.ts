// `tla unnamed-instance.tla.ts` prints "doesn't define Spec" and should print "No error has been found".
// `tla UnnamedInstance.tla` and Java TLC find `Spec` in the instance.
let n = 0

export const step = () => {
  if (n < 2) n++
}

/** @refines ./UnnamedInstance.tla */
export const refines = () => ({ n })
