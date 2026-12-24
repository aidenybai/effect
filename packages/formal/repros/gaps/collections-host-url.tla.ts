// `tla collections-host-url.tla.ts` stops with "tla-ts can't run the host's URL, which JS.tla leaves out". It should
// pass: `Path` of Effect makes and reads URLs, so its conversions can't be checked on the real source.
let count = 0
export const flip = () => {
  count = new URL("file:///a%20b").pathname === "/a%20b" ? 1 - count : 2
}

/** @invariant */
export const isRead = () => count < 2
