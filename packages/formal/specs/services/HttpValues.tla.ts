// @mutant http/UrlParams.ts :: Arr.findLast(self.params, => Arr.findFirst(self.params,
// @mutant http/Headers.ts :: out[name] = name in out ? `${out[name]}, ${value}` : value => out[name] = value
// @mutant http/HttpTraceContext.ts :: encodeURIComponent(Str.toWellFormed(value)) => value
// @mutant http/Headers.ts :: value.replace(/["\\]/g, "\\$&") => value.replace(/["]/g, "\\$&")
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Headers from "effect/http/Headers"
import * as HttpTraceContext from "effect/http/HttpTraceContext"
import * as UrlParams from "effect/http/UrlParams"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"

type Key = "a" | "b" | "__proto__"
type Text = "" | "a" | " " | "&" | "=" | "+" | "%" | "%41" | ";" | "," | "\"" | "\\" | "é" | "😀" | "\ufeff" | "\ud800"

const wellFormed = (text: string) => text.replace(/\ud800/g, "\ufffd")

export const urlParamsRoundTrip = (key: Text, a: Text, b: "" | "&" | "=" | "é") => {
  const params = UrlParams.make([[key, a], [b, key]])
  const parsed = UrlParams.fromInput(new URLSearchParams(UrlParams.toString(params)))
  const expected = [[key, a], [b, key]].map((pair) => pair.map(wellFormed))
  check(JSON.stringify(parsed.params) === JSON.stringify(expected), UrlParams.toString(params))
}

/** The theorems of KeyedListProofs.tla. */
export const urlParamsIsAKeyedList = (a: Key, b: Key, c: Key) => {
  const list = UrlParams.make([[a, "1"], [b, "2"], [a, "3"]])
  const all = (self: UrlParams.UrlParams, key: string) => UrlParams.getAll(self, key).join()
  const set = UrlParams.set(list, c, "4")
  const appended = UrlParams.append(list, c, "4")
  const removed = UrlParams.remove(list, c)
  check(all(set, c) === "4" && set.params.at(-1)![0] === c, "set")
  check(all(removed, c) === "", "remove")
  check(Option.getOrUndefined(UrlParams.getLast(appended, c)) === "4", "append")
  for (const key of ["a", "b", "__proto__"]) {
    const before = all(list, key)
    if (key !== c) {
      check([set, appended, removed].every((self) => all(self, key) === before), `${key} has changed`)
      continue
    }
    check(all(appended, key) === (before === "" ? "4" : `${before},4`), "append lost a value")
  }
  const record = UrlParams.toRecord(list)
  for (const key of new Set([a, b])) check(String(record[key]) === all(list, key), "toRecord")
  const back = UrlParams.fromInput(record)
  check(["a", "b", "__proto__"].every((key) => all(back, key) === all(list, key)), "a record of another list")
}

export const headersIsAKeyedMap = (
  a: "x" | "X" | "__proto__",
  b: "x" | "Y" | "toJSON",
  c: "X" | "y" | "__Proto__" | "tojson"
) => {
  const headers = Headers.fromInput([[a, "1"], [b, "2"]])
  const value = (self: Headers.Headers, key: string) => Option.getOrUndefined(Headers.get(self, key))
  const before = [[a, "1"], [b, "2"]].filter(([key]) => key.toLowerCase() === c.toLowerCase()).map(([, text]) => text)
  check((value(headers, c) ?? "") === before.join(", ") && Headers.has(headers, c) === before.length > 0, "get")
  check(value(Headers.set(headers, c, "3"), c.toUpperCase()) === "3", "set")
  check(value(Headers.append(headers, c, "3"), c) === [...before, "3"].join(", "), "append")
  check(!Headers.has(Headers.remove(headers, c), c), "remove")
  check(Headers.Equivalence(Headers.merge(headers, headers), headers), "merge")
}

export const baggageRoundTrip = (a: Text, b: Text) => {
  const value = a + b
  const header = HttpTraceContext.baggageToHeader(new Map([["k", { value, properties: "p=1" }], ["l", { value: b }]]))
  const parsed = HttpTraceContext.baggageFromHeader(header)
  check([...parsed.keys()].join() === "k,l", `${header} has other members`)
  check(parsed.get("k")!.value === wellFormed(value) && parsed.get("k")!.properties === "p=1", header)
  check(parsed.get("l")!.value === wellFormed(b), header)
}

export const linkRoundTrip = (a: Text, b: Text, type: "next" | "a b" | "\"" | "é") => {
  const line = Headers.formatLink([
    { target: "/x,y;z", rel: ["prev", type], params: { title: a + b } },
    { target: "", rel: [] }
  ])
  const [first, second, ...others] = Headers.parseLink(line)
  check(others.length === 0 && second.target === "" && second.rel.length === 0, `${line} has other links`)
  check(first.target === "/x,y;z" && first.params.title === wellFormed(a + b), `${line} has another title`)
  check(first.rel.length === 2 && first.rel[0] === "prev", `${line} has other relations`)
}

export const traceRoundTrip = (
  traceId: "4bf92f3577b34da6a3ce929d0e0e4736" | "00000000000000000000000000000000" | "4BF9" | "a3ce929d0e0e4736",
  spanId: "00f067aa0ba902b7" | "0000000000000000" | "00f0",
  flags: "00" | "01" | "03" | "fe" | "1" | "zz",
  version: "00" | "01"
) => {
  const span = HttpTraceContext.w3c(Headers.fromInput({ traceparent: `${version}-${traceId}-${spanId}-${flags}` }))
  const isValid = version === "00" && traceId.startsWith("4bf92") && spanId === "00f067aa0ba902b7" &&
    !/^(1|zz)$/.test(flags)
  check(Option.isSome(span) === isValid, `${version}-${traceId}-${spanId}-${flags}`)
  if (Option.isNone(span)) return
  check(span.value.traceId === traceId && span.value.spanId === spanId, "ids")
  check(span.value.sampled === (flags === "01" || flags === "03"), "sampled")
}

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0
