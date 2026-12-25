/**
 * `SchemaTransformation.durationFromString` says that encoding "returns
 * `String(duration)`, producing strings such as `"2000 millis"` or `"10 nanos"`
 * that round-trip through the parser". A duration of 1e21 milliseconds or more
 * is printed with an exponent, `"1e+21 millis"`, which the parser rejects. So
 * `Schema.DurationFromString`, which "is encoded as a parseable `string`",
 * writes a string that it can't read.
 */
import * as Duration from "effect/Duration"
import * as Schema from "effect/Schema"

const duration = Duration.millis(1e21)
const encoded = Schema.encodeSync(Schema.DurationFromString)(duration)
const decoded = Schema.decodeUnknownExit(Schema.DurationFromString)(encoded)

if (decoded._tag === "Failure") {
  console.error(`${JSON.stringify(encoded)} can't be decoded: ${decoded.cause}`)
  process.exitCode = 1
} else if (!Duration.equals(decoded.value, duration)) {
  console.error(`${encoded} decodes to ${decoded.value}`)
  process.exitCode = 1
}
