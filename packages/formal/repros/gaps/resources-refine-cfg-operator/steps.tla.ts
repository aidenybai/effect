// `tla steps.tla.ts` prints "The configuration file substitutes for Limit with the undefined identifier Two".
// It should print "No error has been found": Steps.tla defines Two, and `tla Steps.tla` accepts the file.
let count = 0
export const step = () => {
  if (count < 2) count++
}
/** @refines ./Steps.tla */
export const view = () => ({ count })
