// `Yaml.parse` promises to fail with an `EncodingError` for invalid input, and to follow YAML 1.2.2.
// Section 7.3.3 forbids a plain scalar that starts with `,` `]` `}` `@` or a backtick, and section 8.1
// forbids text after the `|` and `>` of a block scalar. `parse` returns these documents as strings.
// It does reject `%a`, which the same rule forbids. yaml 2.9.1 and js-yaml 4.3.2 reject all of them.
import { Result } from "effect"
import * as Yaml from "effect/encoding/Yaml"

let accepted = 0
for (const text of ["%a", "@a", "`a", ",a", "]a", "}a", "| a", "> a", "a: @b", "a: ]b", "a: }", "- ]"]) {
  const result = Yaml.parse(text)
  if (Result.isSuccess(result)) accepted++
  console.log(JSON.stringify(text), Result.isSuccess(result) ? `=> ${JSON.stringify(result.success)}` : "is rejected")
}
process.exitCode = accepted === 0 ? 0 : 1
