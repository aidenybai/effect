// @heap 10000
// @mutant internal/schema/codegen.ts :: if(R.isSameExit(r)&&item!==R.missing){s.output[index]=item;continue} => if(R.isSameExit(r)&&item!==R.missing)continue
import { check } from "../../src/World.ts"
import { findDifference, installJit } from "./compilers.ts"
import { build, parts } from "./schemas.ts"

// The JIT compiler makes one function for each operation of each node on first use.
const compiled = {
  optional: { encoded: build("optional", ...parts.encoded) },
  array: { encoded: build("array", ...parts.encoded) },
  oneOf: { encoded: build("oneOf", ...parts.encoded) }
}
installJit(Object.values(compiled).flatMap((schemas) => Object.values(schemas)))

export const agreesWithInterpreter = (shape: keyof typeof compiled, part: "encoded") => {
  const difference = findDifference(build(shape, ...parts[part]), compiled[shape][part], shape)
  check(difference === undefined, `the compiled schema differs: ${difference}`)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
