// @mutant Path.ts :: resolvedPath = path + "/" + resolvedPath => resolvedPath = resolvedPath + "/" + path
// @mutant Path.ts :: if (lastSlashIndex !== res.length - 1) { => if (lastSlashIndex === -1) {
import * as Effect from "effect/Effect"
import * as Option from "effect/Option"
import * as Path from "effect/Path"
import { check } from "../../src/World.ts"

/**
 * The conversions to and from a URL are missing, because the runner has no `URL`. Outside of it they agree with Node,
 * except for the path in `repros/bugs/collections-path-to-file-url.ts`.
 */
const path = Effect.runSync(Effect.provide(Effect.service(Path.Path), Path.layer))

const stringsOf = (letters: ReadonlyArray<string>, length: number): Array<string> => {
  const found = [""]
  for (let index = 0, first = 0; index < length; index++) {
    for (const end = found.length; first < end; first++) for (const letter of letters) found.push(found[first] + letter)
  }
  return found
}

const strings = stringsOf(["/", ".", "a"], 5)
const short = stringsOf(["/", ".", "a"], 3)

/** The names that a path walks through; `..` goes back, and stays only where a relative path starts. */
const walk = (text: string): Array<string> => {
  const names: Array<string> = []
  for (const name of text.split("/")) {
    if (name === "" || name === ".") continue
    if (name !== "..") names.push(name)
    else if (names.length > 0 && names[names.length - 1] !== "..") names.pop()
    else if (!text.startsWith("/")) names.push("..")
  }
  return names
}

const normal = (text: string): string => {
  const names = walk(text).join("/")
  const isAbsolute = text.startsWith("/")
  const end = text.endsWith("/") && names !== "" ? "/" : ""
  return isAbsolute ? `/${names}${end}` : names === "" ? (text.endsWith("/") ? "./" : ".") : names + end
}

export const normalizes = () => {
  for (const text of strings) {
    check(path.normalize(text) === normal(text), `normalize ${text}`)
    check(path.isAbsolute(text) === text.startsWith("/"), "isAbsolute")
    const absolute = text.startsWith("/") ? text : `${process.cwd()}/${text}`
    check(path.resolve(text) === `/${walk(absolute).join("/")}`, `resolve ${text}`)
  }
}

export const parts = () => {
  for (const text of strings) {
    const trimmed = text.replace(/\/+$/, "")
    const base = trimmed.slice(trimmed.lastIndexOf("/") + 1)
    check(path.basename(text) === base, `basename ${text}`)
    const above = trimmed.slice(0, trimmed.lastIndexOf("/") + 1).replace(/\/+$/, "")
    const expected = above !== "" ? above : text.startsWith("/") ? "/" : "."
    // As in Node, slashes that come before the last one stay.
    const directory = path.dirname(text)
    check(directory.replace(/\/+$/, "") === expected.replace(/\/$/, ""), `dirname ${text}`)
    const dot = base.lastIndexOf(".")
    const extension = dot <= 0 || base === ".." ? "" : base.slice(dot)
    check(path.extname(text) === extension, `extname ${text}`)
    const parsed = path.parse(text)
    check(parsed.root === (text.startsWith("/") ? "/" : ""), "the root")
    check(parsed.base === base && parsed.name + parsed.ext === base, `parse ${text}`)
    // Node itself splits `/..` into `.` and `.`.
    check(parsed.ext === extension || trimmed === "/..", `the extension of ${text}`)
    check(
      path.normalize(path.format(parsed)) === path.normalize(trimmed === "" ? parsed.root : trimmed),
      `format ${text}`
    )
    if (extension !== "") check(path.basename(text, extension) === base.slice(0, dot), "basename without the extension")
  }
}

export const combines = () => {
  for (const from of short) {
    for (const to of short) {
      check(
        path.join(from, to) === (from + to === "" ? "." : normal([from, to].filter((x) => x !== "").join("/"))),
        "join"
      )
      const root = path.resolve(from)
      const target = path.resolve(from, to)
      check(target === (to.startsWith("/") ? path.resolve(to) : `/${walk(`${root}/${to}`).join("/")}`), "resolve")
      const relative = path.relative(from, to)
      check(path.resolve(from, relative) === path.resolve(to), `relative ${from} ${to}`)
      check(!relative.endsWith("/") && walk(relative).join("/") === relative, "relative is normal")
      const isWithin = !to.startsWith("/") && (target === root || target.startsWith(root === "/" ? "/" : `${root}/`))
      check(Option.getOrUndefined(path.resolveWithin(from, to)) === (isWithin ? target : undefined), "resolveWithin")
    }
  }
}
