// @mutant http/Cookies.ts :: if (index !== -1) result.splice(index, 1) => if (false) result.splice(index, 1)
// @mutant http/Cookies.ts :: (requestPath.startsWith(cookiePath) && => (true &&
// @mutant http/Cookies.ts :: cookiePath(b).length - cookiePath(a).length => 0
// @mutant http/Cookies.ts :: if (!Object.hasOwn(result, key)) { => if (true) {
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Cookies from "effect/http/Cookies"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

type Text = "" | "a" | " " | ";" | "=" | "," | "%" | "%41" | "\"" | "\\" | "\n" | "\u0000" | "é" | "😀" | "\ufeff"
// A lone surrogate throws: repros/bugs/services-cookie-lone-surrogate.ts

const options = {
  none: undefined,
  site: { domain: "example.com", path: "/a", secure: true, sameSite: "lax", maxAge: "90 seconds" },
  flags: { httpOnly: true, partitioned: true, priority: "high", expires: new Date(1000), sameSite: "none" }
} as const satisfies Record<string, Cookies.Cookie["options"]>

export const roundTrip = (a: Text, b: Text, kind: "none" | "site" | "flags") => {
  const value = a + b
  const cookie = Cookies.makeCookieUnsafe("name", value, options[kind])
  const line = Cookies.serializeCookie(cookie)
  const parsed = Cookies.fromSetCookie(line)
  check(Option.getOrUndefined(Cookies.getValue(parsed, "name")) === value, `${line} has another value`)
  check(Cookies.toSetCookieHeaders(parsed).join() === line, `${line} has other attributes`)
  const header = Cookies.toCookieHeader(Cookies.setCookie(parsed, Cookies.makeCookieUnsafe("other", b)))
  const record = Cookies.parseHeader(header)
  check(Object.keys(record).join() === "name,other", `${header} has other names`)
  check(record.name === value && record.other === b, `${header} has other values`)
  // A client sends the cookie with the longest path first.
  check(Cookies.parseHeader(`${header}; name=second`).name === value, "the second cookie of a name wins")
}

/** What is accepted can't add an attribute, a cookie or a header. */
export const rejectsSeparators = (text: Text | "\r" | "x;y" | "a b" | "a=b", field: "name" | "domain" | "path") => {
  const result = Cookies.makeCookie(field === "name" ? text : "name", "", { domain: "d", path: "/", [field]: text })
  if (Result.isFailure(result)) return
  const line = Cookies.serializeCookie(result.success)
  check(line.split(";").length === 3 && !/[\r\n\0]/.test(line), line)
}

type Name = "a" | "b"
type Path = undefined | "/" | "/x"
const cookie = (name: Name, path: Path, value: string) => Cookies.makeCookieUnsafe(name, value, path && { path })
const show = (cookies: ReadonlyArray<Cookies.Cookie>) =>
  cookies.map((self) => `${self.name}:${self.options?.path}:${self.value}`).join()

/** `Unique` and `SetThenGet` of KeyedListProofs.tla with the name, domain and path as the key. */
export const setKeepsOneOfEach = (a: Name, pathA: Path, b: Name, pathB: Path, c: Name, pathC: Path) => {
  const all = [cookie(a, pathA, "1"), cookie(b, pathB, "2"), cookie(c, pathC, "3")]
  const { cookies } = Cookies.fromIterable(all)
  const isSame = (x: Cookies.Cookie, y: Cookies.Cookie) => x.name === y.name && x.options?.path === y.options?.path
  check(show(cookies) === show(all.filter((x, i) => !all.slice(i + 1).some((y) => isSame(x, y)))), show(cookies))
  check(
    show(Cookies.remove(Cookies.fromIterable(all), a).cookies) === show(cookies.filter((x) => x.name !== a)),
    "remove"
  )
}

type Location = "/" | "/x" | "/x/" | "/x/y" | "/xy"

/** The rules of RFC 6265 for a client. */
export const sendsWhatMatches = (
  path: Location,
  request: Location,
  domain: undefined | "example.com" | ".example.com" | "other.com",
  host: "example.com" | "www.example.com" | "badexample.com",
  isSecure: boolean
) => {
  const cookies = Cookies.fromIterable([
    Cookies.makeCookieUnsafe("root", "1", { path: "/" }),
    Cookies.makeCookieUnsafe("deep", "2", { path, domain, secure: isSecure })
  ])
  const jar = Cookies.mergeIntoArray([], "https://example.com/", cookies, 0)
  const isStored = domain !== "other.com"
  check(jar.length === (isStored ? 2 : 1), "a cookie of another host is stored")
  const isPath = request === path || request.startsWith(path.endsWith("/") ? path : `${path}/`)
  const isHost = host === "example.com" || (host === "www.example.com" && domain !== undefined)
  const isSent = isStored && isPath && isHost && !isSecure
  const root = host === "example.com" ? ["root=1"] : []
  const sent = isSent ? (path === "/" ? [...root, "deep=2"] : ["deep=2", ...root]) : root
  const header = Cookies.toRequestCookieHeader(jar, `http://${host}${request}`, 0)
  check((header ?? "") === sent.join("; "), `${header} instead of ${sent.join("; ")}`)
}

/** A cookie takes the place of the one before, or removes it if it has expired. */
export const expires = (maxAge: -1 | 0 | 1 | 60, elapsed: 0 | 999 | 1000 | 59999 | 60000) => {
  // A Max-Age past the last date is never sent: repros/bugs/services-cookie-large-max-age.ts
  const url = "https://example.com/"
  const first = Cookies.mergeIntoArray([], url, Cookies.fromSetCookie(["a=1", "b=1"]), 0)
  const jar = Cookies.mergeIntoArray(first, url, Cookies.fromSetCookie(`a=2; Max-Age=${maxAge}`), 0)
  check(jar.map((self) => self.name + self.value).join() === (maxAge > 0 ? "a2,b1" : "b1"), "jar")
  const isAlive = maxAge * 1000 > elapsed
  check(Cookies.toRequestCookieHeader(jar, url, elapsed) === (isAlive ? "a=2; b=1" : "b=1"), "header")
}

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0
