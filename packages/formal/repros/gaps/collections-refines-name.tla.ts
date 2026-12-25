// `tla collections-refines-name.tla.ts` stops with "r_1 is not defined". It should pass, as it does when the
// function is called `refinesName`.
import * as Option from "effect/Option"

let last = Option.none<number>()
export const store = () => {
  last = Option.some(1)
}
export const reset = () => {
  last = Option.none()
}

/** @refines ./collections_refines_name.tla */
export const r = () => ({ m: Option.isOption(last) ? 0 : 1 })
