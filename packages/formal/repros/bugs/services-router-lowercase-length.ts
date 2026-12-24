// The docs of the router's `caseSensitive` option (`false` by default) say that "Parameter values keep their case
// either way". The router looks routes up in the path in lower case and cuts the parameters out of the original
// path at the same places. "İ" (U+0130) is one character longer in lower case, so after it a parameter loses its
// first character, and a route with a static part after the parameter isn't found. `HttpRouter` uses this router.
import * as FindMyWay from "effect/http/FindMyWay"

const find = (route: FindMyWay.PathInput, url: string, caseSensitive: boolean) => {
  const router = FindMyWay.make<string>({ caseSensitive })
  router.on("GET", route, "found")
  return JSON.stringify(router.find("GET", url)?.params ?? "not found")
}

for (
  const [route, url] of [
    ["/users/:name/posts", "/users/%C4%B0stanbul/posts"],
    ["/İ/:id", "/%C4%B0/abc"]
  ] as const
) {
  const actual = find(route, url, false)
  const expected = find(route, url, true)
  console.log(`${route} for ${url}: ${actual}, and with caseSensitive ${expected}`)
  if (actual !== expected) process.exitCode = 1
}
