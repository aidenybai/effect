// `tla check` on this file fails with "Wrong number of arguments (0) given to operator 'add'"; it should pass.
// The refined module has a variable with the name of an exported action.
let count = 0

export const add = (amount: 1 | 2) => {
  if (count < 4) count += amount
}

/** @refines ./Counter.tla */
export const refinesCounter = () => ({ add: count })
