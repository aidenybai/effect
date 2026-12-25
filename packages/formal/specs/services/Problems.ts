/**
 * Keeps the first law that fails, for an invariant to find. tla-ts runs an action that throws a second time with a
 * trace of every expression, which takes minutes for a law that starts fibers: repros/gaps/runtime-slow-failure.tla.ts.
 */
let problem = ""

export const check = (isRight: boolean, message: string) => {
  if (!isRight && problem === "") problem = message
}

export const getProblem = () => problem
