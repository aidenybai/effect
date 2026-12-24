// @heap 10000
// @mutant internal/schema/codegen.ts :: else{t=step(state,p${index},r);if(t)return t}}` => else{}}`
import { check } from "../../src/World.ts"
import { findDifference, installAot } from "./compilers.ts"
import { build, parts } from "./schemas.ts"

// tla-ts runs at most 65536 characters of generated code in one run, so the shapes have several specs.
const compiled = {
  struct: { encoded: build("struct", ...parts.encoded) },
  optional: { encoded: build("optional", ...parts.encoded) },
  class: { encoded: build("class", ...parts.encoded) },
  defaults: { encoded: build("defaults", ...parts.encoded) }
}
installAot(Object.values(compiled).flatMap((schemas) => Object.values(schemas)))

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
