// The header parser is documented as incremental, so where the chunks end must not matter. An empty chunk, which any
// stream may send, breaks it when the chunk before ended inside a line break: the parser forgets the bytes that it kept
// back, but not that it saw them. The value of the header then swallows the lines after it, up to the body.
import * as HeadersParser from "effect/http/MultipartParser/HeadersParser"

const parse = (...chunks: ReadonlyArray<string>) => {
  const parser = HeadersParser.make()
  for (const chunk of chunks) {
    const result = parser(new TextEncoder().encode(chunk), 0)
    if (result._tag !== "Continue") return JSON.stringify(result._tag === "Headers" ? result.headers : result.reason)
  }
  return "Continue"
}

const without = parse("a: x\r", "\nb: y\r\n\r\nbody")
const withEmpty = parse("a: x\r", "", "\nb: y\r\n\r\nbody")
console.log(`without an empty chunk: ${without}\nwith one:               ${withEmpty}`)
process.exitCode = without === withEmpty ? 0 : 1
