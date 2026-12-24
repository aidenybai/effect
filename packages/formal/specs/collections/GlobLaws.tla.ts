// @mutant internal/glob.ts :: resume += width(name.codePointAt(resume)!) => resume += 2
// @mutant internal/glob.ts :: name.length >= prefix.length + suffix.length && name.startsWith(prefix) => name.startsWith(prefix)
// @mutant internal/glob.ts :: return next | ((next & masks.globstar) << 1) => return next
import * as Glob from "effect/Glob"
import { check } from "../../src/World.ts"
import { any, braces, char, escaped, matches, oneOf, slash, star, textOf } from "./globSupport.ts"
import type { Token } from "./globSupport.ts"

const a = char("a")
const b = char("b")
const dot = char(".")
const globstar: ReadonlyArray<Token> = [star, star]

const sequencesOf = <A>(pieces: ReadonlyArray<A>, length: number): Array<Array<A>> => {
  let last: Array<Array<A>> = [[]]
  const found: Array<Array<A>> = []
  for (let index = 0; index < length; index++) {
    last = last.flatMap((start) => pieces.map((piece) => [...start, piece]))
    found.push(...last)
  }
  return found
}

const joined = (segments: ReadonlyArray<ReadonlyArray<Token>>) =>
  segments.flatMap((segment, index) => index === 0 ? segment : [slash, ...segment])

const agree = (pattern: ReadonlyArray<Token>, paths: ReadonlyArray<string>, withDot: boolean) => {
  const text = textOf(pattern)
  const glob = Glob.make(text, { dot: withDot })
  for (const path of paths) {
    check(Glob.match(glob, path) === matches(pattern, path, withDot), `${text} on ${path}, dot ${withDot}`)
  }
}

/** Stars share a name between them in every way; a star at the end of a name takes nothing. */
export const stars = () => {
  const names = ["a", "b", "ab", "aa", "aba", "abab", "aabb"]
  for (const pattern of sequencesOf([a, b, star], 4)) {
    if (pattern.includes(star) && !textOf(pattern).includes("**")) agree(pattern, names, false)
  }
}

export const names = () => {
  const paths = ["a", "b", ".", "..", ".a", "a.", "a.b", "]", "\u{1F600}", "*", "-"]
  const pieces = [
    a,
    dot,
    any,
    star,
    escaped("*"),
    oneOf("[!a]", (c) => c !== "a"),
    oneOf("[]a-c]", (c) => "]abc".includes(c))
  ]
  for (const pattern of sequencesOf(pieces, 2)) {
    for (const withDot of [false, true]) agree(pattern, paths, withDot)
  }
  agree([a, star, any], ["a", "ab", "a\u{1F600}", "a\u{1F600}b"], false)
}

/** `**` takes any number of segments, but no name with a dot in front unless the option says so. */
export const segments = () => {
  const paths = ["a", "a/", "a/b", "b/a/", "a/b/a", "a/.a", ".a/b", "./a", "a//b", "a/..", "/a", "/a/b"]
  for (const pattern of sequencesOf([[a], [star], globstar, [], [dot]], 3)) {
    if (textOf(joined(pattern)) !== "") agree(joined(pattern), paths, false)
  }
  for (const pattern of sequencesOf([[a], [star], globstar], 3)) agree(joined(pattern), paths, true)
}

export const alternatives = () => {
  const paths = ["a", "b", "ab", "aab", "a/b", "b/a", "b", "a/a/b", ""]
  const inner = [[], [a], [a, slash, b], [star], [star, star], [braces([a], [b]), b]]
  for (const first of inner) {
    for (const second of inner) {
      agree([braces(first, second)], paths, false)
      agree([a, slash, braces(first, second)], paths, false)
      agree([braces(first, second), b], paths, false)
    }
  }
}

/** More than 32 nodes do not fit in a bit mask, so another matcher takes over. */
export const longPatterns = () => {
  const long = Array.from({ length: 33 }, () => [b])
  const paths = ["a", "a/", "a/b", "b/a", "a/b/a", "a/.a", ".a"]
  for (const pattern of sequencesOf([[a], [star], globstar], 3)) {
    agree([braces(joined(pattern), joined(long))], paths, false)
  }
}
