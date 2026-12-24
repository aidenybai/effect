// The docs of `Cause.prettyErrors` say: "Other primitives (`null`, `undefined`, numbers, …) — wrapped in an `Error` with
// message "Unknown error: <value>"". The message has only the value for numbers and booleans.
import * as Cause from "effect/Cause"

for (const value of [5, true, null, undefined, BigInt(1)]) {
  const actual = Cause.prettyErrors(Cause.fail(value))[0].message
  const expected = `Unknown error: ${value}`
  console.log(`${String(value)}: ${JSON.stringify(actual)}, expected ${JSON.stringify(expected)}`)
  if (actual !== expected) process.exitCode = 1
}
