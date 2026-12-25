// @mutant encoding/EncodingError.ts :: readonly [EncodingErrorTypeId]: EncodingErrorTypeId = EncodingErrorTypeId => readonly marker = 1
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that decode.
import "./utf8.ts"
import * as Base64 from "effect/encoding/Base64"
import * as Base64Url from "effect/encoding/Base64Url"
import * as EncodingError from "effect/encoding/EncodingError"
import * as Hex from "effect/encoding/Hex"
import * as Json5 from "effect/encoding/Json5"
import * as Jsonc from "effect/encoding/Jsonc"
import * as Toml from "effect/encoding/Toml"
import * as Yaml from "effect/encoding/Yaml"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

type Module = "Base64" | "Base64Url" | "Hex" | "Json5" | "Jsonc" | "Toml" | "Yaml"

const decoders: Record<Module, readonly [decode: (text: string) => Result.Result<unknown, unknown>, bad: string]> = {
  Base64: [Base64.decode, "a"],
  Base64Url: [Base64Url.decode, "a"],
  Hex: [Hex.decode, "0"],
  Json5: [Json5.parse, "{"],
  Jsonc: [Jsonc.parse, "{"],
  Toml: [Toml.parse, "a ="],
  Yaml: [Yaml.parse, "[a"]
}

/** Some decoders change regular expressions: tla-ts has to see that the law changes something. */
let decoded = 0

/** A text that can't be decoded is an `EncodingError` that names the module and has the text and a message. */
export const badTextIsAnEncodingError = (module: Module) => {
  decoded++
  const [decode, bad] = decoders[module]
  const result = decode(bad)
  check(Result.isFailure(result), "decodes a bad text")
  if (Result.isSuccess(result)) return
  const error = result.failure
  check(EncodingError.isEncodingError(error), "isn't an EncodingError")
  if (!EncodingError.isEncodingError(error)) return
  check(error._tag === "EncodingError" && error.kind === "Decode", `is ${error._tag} of ${error.kind}`)
  check(error.module === module && error.input === bad && error.message !== "", `names ${error.module}`)
}

export const otherValuesAreNot = (value: "error" | "tagged" | "null" | "text") => {
  const values = { error: new Error("no"), tagged: { _tag: "EncodingError" }, null: null, text: "EncodingError" }
  check(!EncodingError.isEncodingError(values[value]), `${value} is an EncodingError`)
}

/**
 * The laws only change what the decoders keep, so one state covers them.
 *
 * @view
 */
export const view = () => 0
