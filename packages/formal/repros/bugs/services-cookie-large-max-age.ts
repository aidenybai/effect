// The docs of `Cookies.mergeIntoArray` say that `Max-Age` is "converted to an absolute `expires` computed from
// `now`", and those of `toRequestCookieHeader` that it "Selects cookies that have not expired at `now`". A
// `Max-Age` past the last date of JavaScript becomes an invalid date, so the cookie is stored but never sent.
// It also takes the place of the cookie that was there. RFC 6265, section 5.2.1, lets a client use its last date.
import * as Cookies from "effect/http/Cookies"

const url = "https://example.com/"
const now = Date.now()
const send = (maxAge: string) =>
  Cookies.toRequestCookieHeader(
    Cookies.mergeIntoArray([], url, Cookies.fromSetCookie(`session=1; Max-Age=${maxAge}`), now),
    url,
    now
  )

console.log("Max-Age=3600:         ", send("3600"))
console.log("Max-Age=9999999999999:", send("9999999999999"))
if (send("9999999999999") !== "session=1") process.exitCode = 1
