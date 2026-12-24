/** A piece of a segment: a character, `?`, `*` or a class, or `{...}` with an alternative for each member. */
export type Token =
  | { readonly text: string; readonly accepts: (char: string) => boolean; readonly isMagic: boolean }
  | { readonly text: "*" }
  | { readonly text: string; readonly alternatives: ReadonlyArray<ReadonlyArray<Token>> }
  | { readonly text: "/" }

type Plain = Exclude<Token, { readonly alternatives: unknown }>

export const char = (value: string): Token => ({
  text: value,
  accepts: (other) => other === value,
  isMagic: false
})
export const escaped = (value: string): Token => ({
  text: `\\${value}`,
  accepts: (other) => other === value,
  isMagic: false
})
export const slash: Token = { text: "/" }
export const star: Token = { text: "*" }
export const any: Token = { text: "?", accepts: () => true, isMagic: true }
export const oneOf = (text: string, accepts: (char: string) => boolean): Token => ({ text, accepts, isMagic: true })
export const braces = (...alternatives: ReadonlyArray<ReadonlyArray<Token>>): Token => ({
  text: `{${alternatives.map(textOf).join(",")}}`,
  alternatives
})

export const textOf = (tokens: ReadonlyArray<Token>) => tokens.map((token) => token.text).join("")

const expand = (tokens: ReadonlyArray<Token>): Array<Array<Plain>> => {
  if (tokens.length === 0) return [[]]
  const [first, ...rest] = tokens
  const ends = expand(rest)
  if (!("alternatives" in first)) return ends.map((end) => [first, ...end])
  return first.alternatives.flatMap((alternative) =>
    expand(alternative).flatMap((start) => ends.map((end) => [...start, ...end]))
  )
}

const splitSegments = (tokens: ReadonlyArray<Plain>): Array<Array<Plain>> => {
  const segments: Array<Array<Plain>> = [[]]
  for (const token of tokens) {
    if (token.text === "/") segments.push([])
    else segments[segments.length - 1].push(token)
  }
  return segments
}

/** Whether the tokens from `index` match the rest of the name, by every way to share it between them. */
const matchesFrom = (
  tokens: ReadonlyArray<Plain>,
  index: number,
  name: ReadonlyArray<string>,
  start: number
): boolean => {
  if (index === tokens.length) return start === name.length
  const token = tokens[index]
  if (!("accepts" in token)) {
    for (let end = start; end <= name.length; end++) if (matchesFrom(tokens, index + 1, name, end)) return true
    return false
  }
  return start < name.length && token.accepts(name[start]) && matchesFrom(tokens, index + 1, name, start + 1)
}

const isMagic = (token: Plain) => !("accepts" in token) || token.isMagic

const matchesSegment = (tokens: ReadonlyArray<Plain>, name: string, dot: boolean): boolean => {
  if (!tokens.some(isMagic)) return matchesFrom(tokens, 0, Array.from(name), 0)
  if (name === "" || name === "." || name === "..") return false
  const [first] = tokens
  const startsWithDot = "accepts" in first && !first.isMagic && first.accepts(".")
  return (dot || startsWithDot || name[0] !== ".") && matchesFrom(tokens, 0, Array.from(name), 0)
}

const matchesSegments = (
  segments: ReadonlyArray<ReadonlyArray<Plain>>,
  names: ReadonlyArray<string>,
  dot: boolean
): boolean => {
  if (segments.length === 0) return names.length === 0
  if (textOf(segments[0]) === "**") {
    return matchesSegments(segments.slice(1), names, dot)
      || (names.length > 0 && matchesSegment([star as Plain], names[0], dot) &&
        matchesSegments(segments, names.slice(1), dot))
  }
  return names.length > 0 && matchesSegment(segments[0], names[0], dot) &&
    matchesSegments(segments.slice(1), names.slice(1), dot)
}

/** Drops empty and `.` segments, except the root of an absolute path. A path can be a lone `.`. */
const clean = <A>(raw: ReadonlyArray<A>, text: (segment: A) => string) => {
  const isAbsolute = raw.length > 1 && text(raw[0]) === ""
  const isKept = (segment: A, index: number) =>
    (isAbsolute && index === 0) || (text(segment) !== "" && text(segment) !== ".")
  const segments = raw.filter(isKept)
  return segments.length === 0
    ? { segments: raw.filter((segment) => text(segment) === ".").slice(0, 1), isDirectory: false }
    : { segments, isDirectory: !isKept(raw[raw.length - 1], raw.length - 1) }
}

const isNetwork = (text: string) => text.startsWith("//") && text.length > 2 && text[2] !== "/"

/** What the docs of Glob say, one rule at a time. */
export const matches = (pattern: ReadonlyArray<Token>, path: string, dot: boolean): boolean => {
  const { isDirectory, segments: names } = clean(path.split("/"), (name) => name)
  if (path === "" || isNetwork(path)) return false
  return expand(pattern).some((tokens) => {
    if (isNetwork(textOf(tokens))) return false
    const raw = splitSegments(tokens)
    const globstar = raw.findIndex((segment) => textOf(segment) === "**")
    if (globstar !== -1 && raw.slice(globstar).some((segment) => textOf(segment) === "." || textOf(segment) === "..")) {
      return false
    }
    const cleaned = clean(raw, textOf)
    return cleaned.segments.length > 0 && (!cleaned.isDirectory || isDirectory) &&
      matchesSegments(cleaned.segments, names, dot)
  })
}
