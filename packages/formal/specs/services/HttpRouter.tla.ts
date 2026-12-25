// @heap 10000
// @mutant http/HttpRouter.ts :: if (self === "*") return `${prefix}/*` => if (self === "*") return `${prefix}*`
// @mutant http/HttpRouter.ts :: return request.modify({ url: rest.startsWith("/") ? rest : "/" + rest }) => return request.modify({ url: rest })
// @mutant http/HttpRouter.ts :: for (const fn of Arr.reverse(middleware)) { => for (const fn of middleware) {
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Effect from "effect/Effect"
import * as Headers from "effect/http/Headers"
import * as HttpRouter from "effect/http/HttpRouter"
import { HttpServerRequest } from "effect/http/HttpServerRequest"
import * as HttpServerResponse from "effect/http/HttpServerResponse"
import { check, World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const world = new World()

/** Answers with the name of the route and the URL that its handler sees. */
const named = (name: string) =>
  Effect.map(HttpServerRequest, ({ url }) => HttpServerResponse.empty({ headers: { route: name, url } }))

const send = (router: HttpRouter.HttpRouter, method: string, url: string) => {
  const make = (fields: Record<string, unknown>): HttpServerRequest =>
    ({ ...fields, modify: (changes: Record<string, unknown>) => make({ ...fields, ...changes }) }) as never
  const exit = world.syncExit(Effect.provideService(
    router.asHttpEffect() as Effect.Effect<HttpServerResponse.HttpServerResponse, unknown, HttpServerRequest>,
    HttpServerRequest,
    make({ method, url, originalUrl: url, headers: Headers.empty })
  ))
  return exit._tag === "Success" ? exit.value.headers : undefined
}

type Prefix = "/a" | "/a/" | "/a/b" | "/:id"
type Rest = "" | "/" | "/x" | "/x/y" | "?q=1" | "/x?q=/a" | "x"

/** A route under a prefix gets what the same route gets without it, and its handler sees the rest of the URL. */
export const prefixIsTransparent = (prefix: Prefix, path: "/x" | "/*" | "/" | "*", rest: Rest) => {
  const plain = world.sync(HttpRouter.make)
  world.sync(plain.add("GET", path, named("route")))
  const under = world.sync(HttpRouter.make)
  world.sync(under.prefixed(prefix).add("GET", path, named("route")))
  const base = prefix === "/:id" ? "/7" : prefix.replace(/\/$/, "")
  const found = send(under, "GET", base + rest)
  if (rest === "x") {
    // A prefix ends with its segment, but a parameter takes all of it
    check((found === undefined) === (prefix !== "/:id" || path === "/x"), `${base}${rest}`)
    return
  }
  // `/` under a prefix is the prefix without a slash
  if (path === "/" && rest.startsWith("/")) return
  const expected = send(plain, "GET", rest.startsWith("/") ? rest : `/${rest}`)
  check(
    (found === undefined) === (expected === undefined),
    `${base}${rest} is ${found === undefined ? "not " : ""}found`
  )
  check(found?.url === expected?.url, `the handler sees ${found?.url} instead of ${expected?.url}`)
}

/** Two prefixes one after the other are one prefix. */
export const prefixesCompose = (outer: Prefix, inner: "/c" | "/c/", rest: Rest) => {
  const nested = world.sync(HttpRouter.make)
  world.sync(nested.prefixed(outer).prefixed(inner).add("GET", "/*", named("route")))
  const single = world.sync(HttpRouter.make)
  world.sync(single.prefixed(`${outer.replace(/\/$/, "")}/c`).add("GET", "/*", named("route")))
  const url = `${outer === "/:id" ? "/7" : outer.replace(/\/$/, "")}/c${rest}`
  check(send(nested, "GET", url)?.url === send(single, "GET", url)?.url, url)
}

/**
 * `*` takes every method, the own route of a path wins over a wildcard, and HEAD falls back to GET. A route for every
 * method takes HEAD first: repros/undecided/services-router-head-catch-all.ts
 */
export const picksRoutes = (method: "GET" | "HEAD" | "POST", all: "none" | "first" | "last") => {
  const router = world.sync(HttpRouter.make)
  const wildcard = router.add("*", "/a/*", named("wildcard"))
  if (all === "first") world.sync(wildcard)
  world.sync(router.add("GET", "/a", named("get")))
  if (all === "last") world.sync(wildcard)
  const route = send(router, method, "/a")?.route
  if (method === "GET") check(route === "get", `GET is ${route}`)
  else if (all !== "none") check(method === "HEAD" || route === "wildcard", `${method} is ${route}`)
  else check(route === (method === "HEAD" ? "get" : undefined), `${method} is ${route}`)
  check(send(router, method, "/a/b")?.route === (all === "none" ? undefined : "wildcard"), "below the prefix")
}

/** The first global middleware is the outermost one, and each runs once. */
export const middlewareOrder = (count: 0 | 1 | 2 | 3, isFound: boolean) => {
  const router = world.sync(HttpRouter.make)
  const log: Array<string> = []
  for (let index = 0; index < count; index++) {
    world.sync(router.addGlobalMiddleware((app) =>
      Effect.ensuring(
        Effect.andThen(Effect.sync(() => void log.push(`+${index}`)), app),
        Effect.sync(() => void log.push(`-${index}`))
      )
    ))
  }
  world.sync(router.add("GET", "/a", named("get")))
  check((send(router, "GET", isFound ? "/a" : "/b") !== undefined) === isFound, "found")
  const order = Array.from({ length: count }, (_, index) => index)
  const expected = [...order.map((index) => `+${index}`), ...order.reverse().map((index) => `-${index}`)]
  check(log.join() === expected.join(), `the order ${log.join()}`)
}
