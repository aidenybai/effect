/** Compares a compiled schema with the interpreter. */
import * as Schema from "effect/Schema"
import * as SchemaAOTCompiler from "effect/schema/SchemaAOTCompiler"
import { runtime } from "effect/schema/SchemaCompiler/runtime"
import * as SchemaJITCompiler from "effect/schema/SchemaJITCompiler"
import * as SchemaAST from "effect/SchemaAST"
import type * as SchemaParser from "effect/SchemaParser"
import { attempt, inputs, type Shape } from "./schemas.ts"

const parseOptions: ReadonlyArray<SchemaAST.ParseOptions | undefined> = [
  undefined,
  { errors: "all" },
  { onExcessProperty: "error" },
  { onExcessProperty: "preserve", propertyOrder: "original" },
  { disableChecks: true }
]

export const installJit = (schemas: ReadonlyArray<Schema.Top>): void => {
  for (const { ast } of schemas) {
    for (const target of [ast, SchemaAST.toType(ast), SchemaAST.flip(ast)]) SchemaJITCompiler.enable(target)
  }
}

/** Loads the module that the ahead-of-time compiler writes for the schemas, as a bundler does. */
export const installAot = (schemas: ReadonlyArray<Schema.Top>): void => {
  const targets = schemas.flatMap(({ ast }): ReadonlyArray<SchemaAOTCompiler.Target> => [
    { ast, operations: ["decode", "is", "make"] },
    { ast: SchemaAST.toType(ast), operations: ["decode", "is", "make"] },
    { ast: SchemaAST.flip(ast), operations: ["decode"] }
  ])
  const source = SchemaAOTCompiler.compile(targets)
  const body = source
    .replace(/^import.*$/m, "")
    .replace(/\n\s+/g, "\n")
    .replace("export function install", "return function install")
  globalThis.Function("runtime", body)(runtime)(targets.map((target) => target.ast))
}

const operations: Record<
  string,
  (schema: any, input: unknown, options: SchemaAST.ParseOptions | undefined) => unknown
> = {
  decode: (schema, input, options) => Schema.decodeUnknownSync(schema)(input, options),
  encode: (schema, input, options) => Schema.encodeUnknownSync(schema)(input, options),
  is: (schema, input) => Schema.is(schema)(input),
  make: (schema, input, options) => schema.make(input, options as SchemaParser.MakeOptions)
}

/** The first call for which the compiled schema and the interpreter differ. */
export const findDifference = (
  interpreted: Schema.Top,
  compiled: Schema.Top,
  shape: Shape
): string | undefined => {
  for (const input of inputs(shape)) {
    for (const options of parseOptions) {
      for (const name in operations) {
        const expected = attempt(() => operations[name](interpreted, input, options))
        const actual = attempt(() => operations[name](compiled, input, options))
        if (expected !== actual) return `${name} gives ${actual}, not ${expected}`
      }
    }
  }
  return undefined
}
