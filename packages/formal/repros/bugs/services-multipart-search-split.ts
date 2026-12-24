// `effect/http/MultipartParser/Search` "creates an incremental byte search for a string boundary", so the way
// that the bytes are split between writes must not matter. A match that is split between two writes is
// lost if the bytes before the split end in two candidates for its start: the search keeps the later one.
// The multipart parser itself isn't affected, because "\r" comes only first in the boundary it looks for.
import * as Search from "effect/http/MultipartParser/Search"

const find = (needle: string, writes: ReadonlyArray<string>): ReadonlyArray<string> => {
  const pieces: Array<string> = []
  const search = Search.make(needle, (index, bytes) => {
    pieces[index] = (pieces[index] ?? "") + new TextDecoder().decode(bytes)
  })
  for (const text of writes) search.write(new TextEncoder().encode(text))
  search.end()
  return pieces
}

const whole = find("aabba", ["xaabbay"])
const split = find("aabba", ["xaabb", "ay"])
console.log("one write: ", whole)
console.log("two writes:", split)
if (whole.join() !== split.join()) process.exit(1)
