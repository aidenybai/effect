// tla distributed-string-constant.tla.ts stops with "Attempted to apply function ... to argument "a", which is not in
// the domain of the function". It should pass with 2 states: the abstract spec reads status["a"], and "a" is the only
// element of the constant in distributed_StringConstant.cfg. It passes when the spec says {"a"} instead of Elements.
let state: "absent" | "pending" = "absent"
export const go = () => {
  state = "pending"
}
/** @refines ./distributed_StringConstant.tla */
export const refinesIt = () => ({ status: { a: state } })
