// @mutant http/FindMyWay/internal/router.ts :: if (!child1.isRegex) return 1 => if (!child1.isRegex) return -1
// @mutant http/FindMyWay/internal/router.ts :: params.splice(brotherNodeState.paramsCount) => params.splice(brotherNodeState.paramsCount + 1)
// @mutant http/FindMyWay/internal/router.ts :: this.singleParamDisabled[method] = true => this.singleParamDisabled[method] = false
// @mutant http/FindMyWay/internal/router.ts :: "%2525" => "%25"
import * as FindMyWay from "effect/http/FindMyWay"
import { check } from "../../src/World.ts"

type Route = "/a/b" | "/a/:p" | "/a/:p-x" | "/:p/b" | "/:p/:q" | "/a/*" | "/:p/*" | "/a" | "/*"
type Path = "/a/b" | "/a/c" | "/a/c-x" | "/c/b" | "/a/c/b" | "/a"

/** A text comes before `:p-x`, and then `:p`, and then `*`. */
const rank = (segment: string) =>
  segment === "*" ? "3" : segment.endsWith("-x") ? "1" : segment.startsWith(":") ? "2" : "0"
const ranks = (route: string) => route.slice(1).split("/").map(rank).join("")

/** The values of the parameters, or undefined if the route doesn't match. */
const match = (route: string, path: string): ReadonlyArray<string> | undefined => {
  const segments = path.slice(1).split("/")
  const parts = route.slice(1).split("/")
  if (parts.length !== segments.length && !(parts.at(-1) === "*" && parts.length < segments.length)) return undefined
  const values: Array<string> = []
  for (let i = 0; i < parts.length; i++) {
    const kind = rank(parts[i])
    if (kind === "3") values.push(segments.slice(i).join("/"))
    else if (kind === "2") values.push(segments[i])
    else if (kind === "0" ? parts[i] !== segments[i] : !segments[i].endsWith("-x")) return undefined
    else if (kind === "1") values.push(segments[i].slice(0, -2))
  }
  return values
}

/** The result is the one that `Wins` in RoutePrecedence.tla, in every order of the registrations. */
export const findsTheFirst = (a: Route, b: Route, c: Route, path: Path) => {
  if (a === b || a === c || b === c) return
  const router = FindMyWay.make<string>()
  for (const route of [a, b, c]) router.on("GET", route, route)
  const [expected] = [a, b, c].filter((route) => match(route, path) !== undefined).sort((x, y) =>
    ranks(x) < ranks(y) ? -1 : 1
  )
  const found = router.find("GET", path)
  check(found?.handler === expected, `${path} finds ${found?.handler} instead of ${expected}`)
  if (found !== undefined) {
    check(Object.values(found.params).join() === match(expected, path)!.join(), `${path} has other parameters`)
  }
  check(router.find("POST", path) === undefined, "a route of another method")
}

// "İ" is left out, it is longer in lower case: repros/bugs/services-router-lowercase-length.ts
type Text = "a" | "A" | "é" | " " | "%" | "%25" | "%2F" | "/" | ";" | "?" | "#" | "+" | ":" | "&"

/** A parameter has the text that was encoded, whatever it is, and nothing is decoded twice. */
export const decodesParameters = (a: Text, b: Text, isStrict: boolean, isLast: boolean) => {
  const router = FindMyWay.make<string>(isStrict ? FindMyWay.strictConfig : {})
  router.on("GET", isLast ? "/x/:p" : "/x/:p/y", "found")
  const url = `/x/${encodeURIComponent(a + b)}${isLast ? "" : "/y"}?q=1`
  const found = router.find("GET", url)
  check(found?.params.p === a + b, `${url} has the parameter ${found?.params.p}`)
  check(found?.searchParams.q === "1", `${url} lost its query`)
}

export const normalizes = (path: "/a" | "/a/" | "//a" | "/A" | "/%61" | "/a;x" | "/a?x" | "/b", isStrict: boolean) => {
  const router = FindMyWay.make<string>(isStrict ? FindMyWay.strictConfig : {})
  router.on("GET", "/a", "found")
  check(
    (router.find("GET", path) !== undefined) === (path === "/a" || path === "/a?x" || (!isStrict && path !== "/b")),
    path
  )
}

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0
