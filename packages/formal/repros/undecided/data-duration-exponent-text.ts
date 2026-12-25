// The type `Duration.Input` has `${number} seconds`, so `${seconds} seconds` compiles for every number. A tiny or huge
// number is printed with an exponent, and then the text is refused. The same number as `Duration.seconds(n)` works.
import * as Duration from "effect/Duration"

let hasThrown = false
for (const seconds of [0.5, 1e-7, 1e21]) {
  const input: Duration.Input = `${seconds} seconds`
  try {
    console.log(input, "=>", Duration.toMillis(Duration.fromInputUnsafe(input)))
  } catch (error) {
    hasThrown = true
    console.log(input, "=>", String(error), "but Duration.seconds gives", Duration.toMillis(Duration.seconds(seconds)))
  }
}
process.exitCode = hasThrown ? 1 : 0
