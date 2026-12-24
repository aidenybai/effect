// @mutant JsonPointer.ts :: return token.replace(/~1/g, "/").replace(/~0/g, "~") => return token.replace(/~0/g, "~").replace(/~1/g, "/")
// @mutant JsonPointer.ts :: return encodeURI(escapeToken(token)).replace(/#/g, "%23") => return encodeURI(escapeToken(token))
import * as JsonPointer from "effect/JsonPointer"
import { check } from "../../src/World.ts"

const words = (letters: ReadonlyArray<string>, length: number): Array<string> => {
  const found = [""]
  let first = 0
  for (let size = 0; size < length; size++) {
    const end = found.length
    for (; first < end; first++) for (const letter of letters) found.push(found[first] + letter)
  }
  return found
}

/** RFC 6901, one character at a time. */
const decode = (token: string) => {
  let read = ""
  for (let index = 0; index < token.length; index++) {
    if (token[index] !== "~") read += token[index]
    else read += token[++index] === "0" ? "~" : "/"
  }
  return read
}

export const escapes = () => {
  const seen = new Set<string>()
  const all = words(["~", "/", "0", "1"], 4)
  for (const token of all) {
    const escaped = JsonPointer.escapeToken(token)
    check(JsonPointer.unescapeToken(escaped) === token, "unescapeToken undoes escapeToken")
    check(decode(escaped) === token, "a reader of RFC 6901 gets the token back")
    check(!escaped.includes("/"), "an escaped token has no separator")
    seen.add(escaped)
  }
  check(seen.size === all.length, "two tokens never look the same")
}

const same = (actual: unknown, expected: unknown) => JSON.stringify(actual) === JSON.stringify(expected)

export const formatsFragments = () => {
  for (const token of words(["~", "/", "#", "%", "2", "é", "\u{1F600}"], 3)) {
    const fragment = JsonPointer.formatUriFragment([token, "x"])
    check(/^#[\w/~%!$&'()*+,;=:@.?-]*$/.test(fragment), "a fragment has only the characters of a URI fragment")
    check(same(JsonPointer.parseUriFragment(fragment), [token, "x"]), "parseUriFragment undoes formatUriFragment")
  }
  const some = ["", "a", "/", "~1"]
  for (const first of some) {
    for (const second of some) {
      for (const path of [[], [first], [first, second]]) {
        const fragment = JsonPointer.formatUriFragment(path)
        check(same(JsonPointer.parseUriFragment(fragment), path), "a path of any length comes back")
      }
    }
  }
  for (const fragment of ["a", "/a", "#a", "#/~", "#/~2", "#/%", "#/%zz", "#/é", "#/a#", "#/ "]) {
    check(JsonPointer.parseUriFragment(fragment) === undefined, "what isn't a pointer has no path")
  }
}
