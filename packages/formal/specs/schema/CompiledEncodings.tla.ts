// @heap 10000
// @mutant internal/schema/codegen.ts :: {s.output[index]=value} => {s.output[index]=item}
import { check } from "../../src/World.ts"
import { findDifference, installAot } from "./compilers.ts"
import { build, parts } from "./schemas.ts"

// tla-ts runs at most 65536 characters of generated code in one run, so the shapes have several specs.
const compiled = {
  array: { encoded: build("array", ...parts.encoded) },
  nonEmpty: { encoded: build("nonEmpty", ...parts.encoded) },
  tuple: { encoded: build("tuple", ...parts.encoded) },
  tupleRest: { encoded: build("tupleRest", ...parts.encoded) },
  record: { encoded: build("record", ...parts.encoded) },
  structRest: { encoded: build("structRest", ...parts.encoded) },
  anyOf: { encoded: build("anyOf", ...parts.encoded) },
  oneOf: { encoded: build("oneOf", ...parts.encoded) }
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
