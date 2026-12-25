// @heap 10000
// @mutant internal/schema/codegen.ts :: {${output}=${candidate};break} => {${output}=${candidate}}
// @mutant internal/schema/codegen.ts :: if(!${fixedKeys}.has(${key})&&!${fixedKeys}.has(${decodedKey})){${assign}} => {${assign}}
import { check } from "../../src/World.ts"
import { findDifference, installAot } from "./compilers.ts"
import { build, parts } from "./schemas.ts"

// tla-ts runs at most 65536 characters of generated code in one run, so the shapes have several specs.
const compiled = {
  array: { nested: build("array", ...parts.nested) },
  nonEmpty: { nested: build("nonEmpty", ...parts.nested) },
  tuple: { nested: build("tuple", ...parts.nested) },
  tupleRest: { nested: build("tupleRest", ...parts.nested) },
  record: { nested: build("record", ...parts.nested) },
  structRest: { nested: build("structRest", ...parts.nested) },
  anyOf: { nested: build("anyOf", ...parts.nested) },
  oneOf: { nested: build("oneOf", ...parts.nested) }
}
installAot(Object.values(compiled).flatMap((schemas) => Object.values(schemas)))

export const agreesWithInterpreter = (shape: keyof typeof compiled, part: "nested") => {
  const difference = findDifference(build(shape, ...parts[part]), compiled[shape][part], shape)
  check(difference === undefined, `the compiled schema differs: ${difference}`)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
