// tla counter.tla.ts prints "Multiply-defined symbol 'Slots': this definition or declaration conflicts with
// the one at line 13777 of module ESRuntime". It should print "No error has been found": the names of a
// spec that a program refines shouldn't meet those of tla-ts's own modules.
let used = 0

export const take = () => {
  if (used < 2) used++
}

/** @refines ./Counter.tla */
export const refinesCounter = () => ({ used })
