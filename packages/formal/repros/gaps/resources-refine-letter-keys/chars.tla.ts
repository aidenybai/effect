// `tla repros/gaps/resources-refine-letter-keys/chars.tla.ts` prints `Attempted to apply function ... to argument "c", which is not in the domain of the function`; it should print `No error has been found`, as it does with the keys "k1" and "k2".
type Key = "a" | "c"
const last = { a: 0, c: 0 }
export const use = (key: Key) => {
  last[key] = 1
}
/** @refines ./Chars.tla */
export const view = () => ({ last: { ...last } })
