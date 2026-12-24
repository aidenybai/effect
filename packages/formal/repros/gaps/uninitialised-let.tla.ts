// tla uninitialised-let.tla.ts takes 19 s for its 49 initial states. It should take about as long as
// an action that sets both variables, 4 s: tla-ts runs the whole program again for each initial state.
import * as Option from "effect/Option"

let left!: number
let right!: number

export const keepsValue = () => Option.getOrElse(Option.some(left), () => right) === left
