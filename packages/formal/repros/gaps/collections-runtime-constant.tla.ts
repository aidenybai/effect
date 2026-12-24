// `tla collections-runtime-constant.tla.ts` stops with "TlaStepEngineFallback: a runtime whose Empty or Absent
// isn't a model value". It should pass: `Absent` is a constant of the abstract spec, not of the runtime.
let count = 0
export const flip = () => {
  count = 1 - count
}

/** @refines ./collections_runtime_constant.tla */
export const refinesConstant = () => ({ m: 0 })
