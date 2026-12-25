// `HttpRouter` answers a HEAD request with the GET route of its path. A catch-all route for every method, such as a page
// for unknown paths, breaks this: `HEAD /a` becomes a 404 while `GET /a` is a 200. RFC 9110 (9.3.2) wants the same
// status and headers for both. The router only looks for a GET route when no route at all matches HEAD.
// No doc or test of Effect mentions the fallback, and a route for every method does name HEAD.

import * as HttpRouter from "effect/http/HttpRouter"
import * as HttpServerResponse from "effect/http/HttpServerResponse"
import * as Layer from "effect/Layer"

const found = HttpRouter.add("GET", "/a", HttpServerResponse.text("a"))
const unknown = HttpRouter.add("*", "/*", HttpServerResponse.text("unknown path", { status: 404 }))

const statuses = async (routes: Layer.Layer<never, never, HttpRouter.HttpRouter>) => {
  const { dispose, handler } = HttpRouter.toWebHandler(routes, { disableLogger: true })
  const get = await handler(new Request("http://localhost/a"))
  const head = await handler(new Request("http://localhost/a", { method: "HEAD" }))
  await dispose()
  return `GET ${get.status}, HEAD ${head.status}`
}

const alone = await statuses(found)
const together = await statuses(Layer.mergeAll(found, unknown))
console.log(`alone: ${alone}\nwith a catch-all route: ${together}`)
process.exitCode = together === alone ? 0 : 1
