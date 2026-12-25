// @heap 10000
// @mutant internal/schema/codegen.ts :: `if(${input}!==void 0)return ${invalid}` => `if(${input}!=null)return ${invalid}`
import { check } from "../../src/World.ts"
import { findDifference, installAot } from "./compilers.ts"
import { build, parts } from "./schemas.ts"

// tla-ts runs at most 65536 characters of generated code in one run, so the shapes have several specs.
const compiled = {
  struct: { checked: build("struct", ...parts.checked), nested: build("struct", ...parts.nested) },
  optional: { checked: build("optional", ...parts.checked), nested: build("optional", ...parts.nested) },
  checked: { checked: build("checked", ...parts.checked), nested: build("checked", ...parts.nested) }
}
installAot(Object.values(compiled).flatMap((schemas) => Object.values(schemas)))

export const agreesWithInterpreter = (shape: keyof typeof compiled, part: "checked" | "nested") => {
  const difference = findDifference(build(shape, ...parts[part]), compiled[shape][part], shape)
  check(difference === undefined, `the compiled schema differs: ${difference}`)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
