// tla data-constant-names.tla.ts says "Multiply-defined symbol 'Last'", as the module of tla-ts for the runtime of
// JavaScript has an operator with the name of the constant of the spec. It should pass: `tla check` does, for the spec.
let count = 0

export const increment = () => {
  if (count < 3) count++
}

/** @refines ./data-specs/ConstantNames.tla */
export const refinesConstantNames = () => ({ count })
