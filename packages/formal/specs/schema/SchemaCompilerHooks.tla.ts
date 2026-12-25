// @mutant internal/schema/compilerRegistry.ts :: return this.save("is", this.operation("is")) => return this.save("is", undefined)
// @mutant SchemaParser.ts :: if (output !== CompilerRegistry.invalid) return output as T => if (output !== undefined) return output as T
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Schema from "effect/Schema"
import * as SchemaCompiler from "effect/schema/SchemaCompiler"
import * as SchemaIssue from "effect/SchemaIssue"
import * as SchemaParser from "effect/SchemaParser"
import { check } from "../../src/World.ts"

/** What `Schema.String.check(isMinLength(6))` does, by hand, with a record of the operations that run. */
const makeDecoder = (calls: Array<string>, has: { is: boolean; decode: boolean }): SchemaCompiler.CompiledDecoder => {
  const isValid = (input: unknown) => typeof input === "string" && input.length > 5
  return {
    ...(has.is
      ? {
        is: (input: unknown) => {
          calls.push("is")
          return isValid(input)
        }
      }
      : {}),
    ...(has.decode
      ? {
        decode: (input: unknown) => {
          calls.push("decode")
          return isValid(input) ? input : input === SchemaCompiler.missing ? input : SchemaCompiler.invalid
        }
      }
      : {}),
    decodeEffect: (input, options) => {
      calls.push("decodeEffect")
      if (input === SchemaCompiler.missing) return Effect.succeed(input)
      return isValid(input)
        ? Effect.succeed(input)
        : Effect.fail(new SchemaIssue.InvalidValue({ message: "from the hook" }, input, options))
    }
  }
}

/** The fast operation runs first and alone for a valid input, and the detailed one gives the issue of an invalid one. */
export const detailedDecodingFollowsTheFastOne = (
  input: "short" | "longer",
  hasIs: boolean,
  hasDecode: boolean,
  operation: "is" | "sync" | "parser" | "exit",
  isNested: boolean
) => {
  const calls: Array<string> = []
  const leaf = Schema.String.check(Schema.isMinLength(6))
  SchemaCompiler.set(leaf.ast, makeDecoder(calls, { is: hasIs, decode: hasDecode }))
  const schema: Schema.Codec<any> = isNested ? Schema.Struct({ a: leaf }) : leaf
  const value = isNested ? { a: input } : input
  const isValid = input === "longer"
  if (operation === "is") {
    check(Schema.is(schema)(value) === isValid, "the guard differs")
  } else if (operation === "exit") {
    const exit = Schema.decodeUnknownExit(schema)(value)
    check(Exit.isSuccess(exit) === isValid, "the exit differs")
  } else {
    let message = ""
    try {
      if (operation === "parser") SchemaParser.decodeUnknownSync(schema)(value)
      else Schema.decodeUnknownSync(schema)(value)
    } catch (error) {
      const { cause, message: own } = error as Error
      message = SchemaIssue.isIssue(cause) ? SchemaIssue.defaultFormatter(cause) : own
    }
    check(message.includes("from the hook") === !isValid, `throws ${message}`)
  }
  const expected = operation === "is" && hasIs && !isNested
    ? "is"
    : hasDecode
    ? isValid ? "decode" : "decode,decodeEffect"
    : "decodeEffect"
  check(calls.join() === expected, `runs ${calls} instead of ${expected}`)
}

/** A missing key goes through the hook as `missing`, and the parent reports or omits it. */
export const missingKeysPassThrough = (isOptional: boolean, hasDecode: boolean) => {
  const calls: Array<string> = []
  const key = isOptional
    ? Schema.optionalKey(Schema.String.check(Schema.isMinLength(6)))
    : Schema.String.check(Schema.isMinLength(6))
  SchemaCompiler.set(key.ast, makeDecoder(calls, { is: false, decode: hasDecode }))
  const exit = Schema.decodeUnknownExit(Schema.Struct({ a: key }) as Schema.Codec<any>)({})
  check(Exit.isSuccess(exit) === isOptional, "a missing key is treated wrongly")
  if (Exit.isSuccess(exit)) check(!("a" in exit.value), "a missing key is in the output")
}

/** The hook may return a value that is the marker of a failure, which its detailed decoder accepts. */
export const theMarkerCanBeAValue = (isNested: boolean) => {
  const schema = Schema.Unknown.annotate({})
  SchemaCompiler.set(schema.ast, {
    decode: () => SchemaCompiler.invalid,
    decodeEffect: (input) => Effect.succeed(input)
  })
  const { invalid } = SchemaCompiler
  const output: any = isNested
    ? Schema.decodeUnknownSync(Schema.Struct({ a: schema }) as Schema.Codec<any>)({ a: invalid }).a
    : Schema.decodeUnknownSync(schema as Schema.Codec<any>)(invalid)
  check(output === invalid, "the marker isn't the value")
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
