// The docs of `Formatter.formatJson` say that "`Redactable` values are automatically redacted before serialization".
// When the redacted form of a value is itself a `Redactable`, such as the headers of a request, `formatJson` prints what
// that one hides. `Formatter.format` redacts it. The docs of `Redactable.redact` say "Redaction is not recursive", for
// values inside the returned object, so this may be meant.
import * as Formatter from "effect/Formatter"
import * as Redactable from "effect/Redactable"

const headers = {
  authorization: "s3cr3t",
  [Redactable.symbolRedactable]: () => ({ authorization: "<redacted>" })
}
const request = { body: "private", headers, [Redactable.symbolRedactable]: () => headers }

console.log("format:                 ", Formatter.format(request))
console.log("formatJson:             ", Formatter.formatJson(request))
console.log("formatJson of { headers }:", Formatter.formatJson({ headers }))
process.exitCode = Formatter.formatJson(request).includes("s3cr3t") ? 1 : 0
