// The docs of `Cookies.makeCookie` say that it "Returns a `CookiesError` in the `Result` failure channel when
// validation fails". A value with an unpaired surrogate can't be encoded, and `makeCookie` throws the `URIError`
// of `encodeURIComponent` instead. `set`, `setAll` and `HttpServerResponse.setCookie` go through it too.
// `HttpTraceContext` and `UrlParams` replace such a surrogate with U+FFFD.
import * as Cookies from "effect/http/Cookies"
import * as Result from "effect/Result"

try {
  const result = Cookies.makeCookie("name", "\ud800")
  console.log("returned a", Result.isFailure(result) ? "failure" : "success")
} catch (error) {
  console.log("makeCookie threw", String(error))
  process.exitCode = 1
}
