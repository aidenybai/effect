// @mutant schema/SchemaJITCompiler/enable.ts :: install(compiler) => void [install, compiler]
// oxlint-disable-next-line import/no-unassigned-import -- The import turns the compiler on.
import "effect/schema/SchemaJITCompiler/enable"
import * as Exit from "effect/Exit"
import * as Schema from "effect/Schema"
import { check } from "../../src/World.ts"

let compilations = 0
const HostFunction = globalThis.Function
globalThis.Function = new Proxy(HostFunction, {
  apply: (target, self, args) => {
    compilations++
    return Reflect.apply(target, self, args)
  }
})

/** After the import, every schema is compiled, without a call for it, and decodes as the documentation says. */
export const importCompilesEachSchema = (a: "text" | "number" | "missing", b: "2" | "x", isExtra: boolean) => {
  const before = compilations
  const schema = Schema.Struct({ a: Schema.optionalKey(Schema.String), b: Schema.FiniteFromString })
  const input = { ...(a === "missing" ? {} : { a: a === "number" ? 1 : a }), b, ...(isExtra ? { c: 1 } : {}) }
  const exit = Schema.decodeUnknownExit(schema)(input)
  check(compilations > before, "nothing is compiled")
  check(Exit.isSuccess(exit) === (a !== "number" && b === "2"), "accepts another input")
  if (Exit.isSuccess(exit)) {
    const expected = a === "missing" ? { b: 2 } : { a, b: 2 }
    check(JSON.stringify(exit.value) === JSON.stringify(expected), `gives ${JSON.stringify(exit.value)}`)
  }
}

/**
 * The laws only change counters, so one state covers them.
 *
 * @view
 */
export const view = () => 0
