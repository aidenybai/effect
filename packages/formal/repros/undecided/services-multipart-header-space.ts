// A parser that gets the body in chunks must give the same parts wherever the chunks end, and the multipart
// parser skips the spaces after the colon of a header. When a chunk ends right after the colon or after the
// first space, the parser can't see the next byte, takes the value as started and keeps the spaces in it.
// `part.headers` is then different from one upload to the next.
// No doc or test says that the values of headers don't depend on the chunks.

import * as MultipartParser from "effect/http/MultipartParser"

const parse = (chunks: ReadonlyArray<string>) => {
  const values: Array<string | ReadonlyArray<string>> = []
  const parser = MultipartParser.make({
    headers: { "content-type": "multipart/form-data; boundary=x" },
    onField: (info) => values.push(info.headers["x-kind"]),
    onFile: () => () => {},
    onError: (error) => console.log("error", error),
    onDone: () => {}
  })
  for (const chunk of chunks) parser.write(new TextEncoder().encode(chunk))
  parser.end()
  return JSON.stringify(values)
}

const start = "--x\r\nContent-Disposition: form-data; name=\"a\"\r\nX-Kind:"
const end = " blue\r\n\r\nvalue\r\n--x--\r\n"
console.log("one chunk: ", parse([start + end]))
console.log("two chunks:", parse([start, end]))
if (parse([start + end]) !== parse([start, end])) process.exitCode = 1
