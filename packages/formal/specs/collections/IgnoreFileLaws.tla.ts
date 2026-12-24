// @mutant IgnoreFile.ts :: nodes.push(globstar, segment, end) => nodes.push(segment, end)
// @mutant IgnoreFile.ts :: nodes.push(anySegment, globstar) => nodes.push(globstar)
// @mutant IgnoreFile.ts :: tokens.push({ _tag: "GroupStart" }, { _tag: "GroupBody" }) => tokens.push({ _tag: "StarAll" })
import * as IgnoreFile from "effect/IgnoreFile"
import * as PathFilter from "effect/PathFilter"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"
import { decide } from "./filterSupport.ts"
import type { Rule } from "./filterSupport.ts"
import { any, char, escaped, matches, oneOf, slash, star, textOf } from "./globSupport.ts"
import type { Token } from "./globSupport.ts"

const a = char("a")
const b = char("b")
const globstar: ReadonlyArray<Token> = [star, star]

interface Line {
  readonly isNegated: boolean
  readonly tokens: ReadonlyArray<Token>
  readonly directoryOnly?: boolean
}

const written = ({ directoryOnly, isNegated, tokens }: Line) =>
  `${isNegated ? "!" : ""}${textOf(tokens)}${directoryOnly === true ? "/" : ""}`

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

const paths = ["a", "b", ".a", "a/b", "b/a", "a/b/b", "b/.a/a"]

const agree = (
  filter: PathFilter.PathFilter,
  rules: ReadonlyArray<Rule>,
  directories: ReadonlyArray<boolean>,
  text: string
) => {
  for (const path of paths) {
    for (const isDirectory of directories) {
      const winner = decide(rules, false, path.split("/"), isDirectory)
      const isIgnored = winner !== -1 && rules[winner].isExclude
      check(
        PathFilter.excludes(filter, path, { directory: isDirectory }) === isIgnored,
        `${JSON.stringify(text)} on ${path}${isDirectory ? "/" : ""}`
      )
    }
  }
}

/** A line of a `.gitignore` as a glob: without a slash in front or inside, it matches a name at any depth. */
const gitRule = (line: Line): Rule => {
  const { directoryOnly, isNegated, tokens } = line
  const below = tokens[0] === slash ? tokens.slice(1) : tokens
  const text = textOf(below)
  const pattern = !tokens.includes(slash)
    ? [...globstar, slash, ...below]
    // At the end, `**` stands for what is inside, so for one name or more.
    : text === "**" || text.endsWith("/**")
    ? [...below, slash, star]
    : below
  return {
    isExclude: !isNegated,
    subtree: isNegated ? "self" : "barrier",
    matches: (path, isDirectory) => (isDirectory || directoryOnly !== true) && matches(pattern, path.join("/"), true)
  }
}

const git = (lines: ReadonlyArray<Line>, directories: ReadonlyArray<boolean>) => {
  const text = lines.map(written).join("\n")
  agree(IgnoreFile.gitignore(text), lines.map(gitRule), directories, text)
}

const segments: ReadonlyArray<ReadonlyArray<Token>> = [[a], [star], globstar]

export const gitPatterns = () => {
  for (const pattern of sequencesOf(segments, 3)) {
    git([{ isNegated: false, tokens: joined(pattern) }], [false])
    if (pattern.length > 2) continue
    git([{ isNegated: false, tokens: [slash, ...joined(pattern)] }], [false])
    git([{ isNegated: false, tokens: joined(pattern), directoryOnly: true }], [false, true])
  }
  for (const name of sequencesOf([a, star, any, escaped("a"), oneOf("[!b]", (c) => c !== "b")], 2)) {
    if (textOf(name) !== "**") git([{ isNegated: false, tokens: name }], [false])
  }
}

/** The last line that matches wins, but nothing in an ignored directory comes back. */
export const gitExceptions = () => {
  const patterns = [[a], [b], [a, slash, b], [slash, a], [a, slash, star], [a, slash, ...globstar]]
  for (const first of patterns) {
    for (const second of patterns) {
      git([{ isNegated: false, tokens: first }, { isNegated: true, tokens: second }], [false])
      git([
        { isNegated: false, tokens: first },
        { isNegated: true, tokens: second },
        { isNegated: false, tokens: [a, slash, b, slash, b] }
      ], [false])
    }
  }
}

/** Comments, blanks, line ends and spaces. */
export const gitLines = () => {
  const excludes = (source: string, path: string, scope?: string) =>
    PathFilter.excludes(IgnoreFile.gitignore(source, { scope }), path)
  check(!excludes("#a\n\n", "#a") && excludes("\\#a", "#a") && excludes("\\!a", "!a"), "escaped first characters")
  check(excludes("a \r\nb", "a") && excludes("a\\ ", "a ") && !excludes("a\\ ", "a"), "spaces at the end")
  check(excludes("\uFEFFa", "a"), "a byte order mark")
  check(!excludes("[a\n\\\n!", "[a") && excludes("[a\nb", "b"), "a malformed line matches nothing")
  check(excludes("/a", "b/a", "b") && !excludes("/a", "a", "b") && !excludes("b", "b", "b"), "a scope")
}

/** A pattern of a `.dockerignore`: `**` takes slashes too, and with a slash after it may take nothing. */
const dockerMatches = (tokens: ReadonlyArray<Token>, path: string): boolean => {
  if (tokens.length === 0) return path === ""
  const [first, second, third] = tokens
  if (first.text === "*" && second?.text === "*") {
    if (tokens.length === 2 || (tokens.length === 3 && third === slash)) return true
    const rest = tokens.slice(third === slash ? 3 : 2)
    if (third === slash && dockerMatches(rest, path)) return true
    for (let index = 0; index <= path.length; index++) {
      const isCut = third !== slash || path[index - 1] === "/"
      if (isCut && dockerMatches(rest, path.slice(index))) return true
    }
    return false
  }
  if (first.text === "*") {
    for (let index = 0; index <= path.length; index++) {
      if (dockerMatches(tokens.slice(1), path.slice(index))) return true
      if (path[index] === "/") return false
    }
    return false
  }
  if (path === "") return false
  if (first === slash) return path[0] === "/" && dockerMatches(tokens.slice(1), path.slice(1))
  // A class in Docker is one of a regular expression, so a negated one takes a slash too.
  return "accepts" in first && (first !== any || path[0] !== "/") && first.accepts(path[0]) &&
    dockerMatches(tokens.slice(1), path.slice(1))
}

const docker = (lines: ReadonlyArray<Line>) => {
  const text = lines.map(written).join("\n")
  const parsed = IgnoreFile.dockerignore(text)
  if (Result.isFailure(parsed)) return check(false, `${text}: ${parsed.failure.message}`)
  const rules = lines.map(({ isNegated, tokens }): Rule => ({
    isExclude: !isNegated,
    subtree: "inherit",
    matches: (path) => dockerMatches(tokens, path.join("/"))
  }))
  agree(parsed.success, rules, [false], text)
}

/** `|` and `{2}` have no place here: `repros/bugs/collections-dockerignore-alternation.ts` shows what goes wrong. */
export const dockerPatterns = () => {
  for (const pattern of sequencesOf(segments, 3)) docker([{ isNegated: false, tokens: joined(pattern) }])
  for (const name of sequencesOf([a, star, any, slash, oneOf("[^b]", (c) => c !== "b")], 3)) {
    const text = textOf(name)
    // Docker drops slashes around a pattern and doubled ones, and three stars are a case of their own.
    if (/^\/|\/$|\/\/|\*\*/.test(text)) continue
    docker([{ isNegated: false, tokens: name }])
  }
}

/** An exception brings a path back even from an ignored directory. */
export const dockerExceptions = () => {
  const patterns = [[a], [star], [a, slash, b], [a, slash, star], [...globstar, slash, b], [a, slash, b, slash, b]]
  for (const first of patterns) {
    for (const second of patterns) {
      docker([{ isNegated: false, tokens: first }, { isNegated: true, tokens: second }])
      docker([
        { isNegated: false, tokens: first },
        { isNegated: true, tokens: second },
        { isNegated: false, tokens: [a] }
      ])
    }
  }
}

export const dockerErrors = () => {
  const fails = (source: string) => {
    const parsed = IgnoreFile.dockerignore(source)
    return Result.isFailure(parsed) ? [parsed.failure.line, parsed.failure.pattern].join() : "none"
  }
  for (const pattern of ["!", "[a", "[*]", "[?]", "a*\\", "^a", "\\d", "[[:foo:]]", "\\\u00E9"]) {
    check(fails(`a\n#b\n\n ${pattern} `) === `4,${pattern}`, `${pattern} is rejected`)
  }
  for (const pattern of ["a", "[\\*]", "\\^a", "a\\\\", "[[:alpha:]]", "[[:^digit:]]", "[^a]", "!a"]) {
    check(fails(pattern) === "none", `${pattern} is fine`)
  }
  for (const source of ["./a", "/a", "a/", " a ", "#b\na", "b/../a", "a\r\n"]) {
    const parsed = IgnoreFile.dockerignore(source)
    check(Result.isSuccess(parsed) && PathFilter.excludes(parsed.success, "a"), `${source} means a`)
  }
}
