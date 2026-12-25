// @heap 10000
// @mutant encoding/Xml.ts :: else if (c === GT && this.aux >= 2) return i + 1 => else if (c === GT && this.aux >= 3) return i + 1
// @mutant encoding/Xml.ts :: this.pendingStart = this.base + i => this.pendingStart = i
// @mutant encoding/Xml.ts :: "&#10;" : => "\n" :
import * as Xml from "effect/encoding/Xml"
import { check } from "../../src/World.ts"
import { isSplitInvariant, run } from "./stream.ts"

type Content =
  | "text"
  | "\r"
  | "\n"
  | "&amp;"
  | "&#xD;"
  | "&x;"
  | "<b x='1\r\n2'>"
  | "</b>"
  | "<c/>"
  | "<!--c-->"
  | "<?p d?>"
  | "<![CDATA[x]]y]]>"
  | "]]>"
  | "<"
  | "\""

export const contentIsSplitInvariant = (a: Content, b: Content) => {
  check(isSplitInvariant(() => Xml.decodeString(), `<a>${a}${b}</a>`), "a split changes the events")
}

type Prolog =
  | "\uFEFF"
  | " "
  | "\r\n"
  | "<?xml version='1.0'?>"
  | "<?p?>"
  | "<!-- - -->"
  | "<!DOCTYPE a>"
  | "<!DOCTYPE a [<!ENTITY x 'y>'> <!-- ' --> ]>"
  | "&"

export const prologIsSplitInvariant = (a: Prolog, b: Prolog, end: "" | " " | "<b/>") => {
  check(isSplitInvariant(() => Xml.decodeString(), `${a}${b}<a/>${end}`), "a split changes the events")
}

export const positionsAreSplitInvariant = (a: "\r" | "\n" | "x", b: "\r" | "\n" | "x", c: "\r" | "\n" | "<") => {
  const decoder = () => Xml.decodeString({ positions: true })
  check(isSplitInvariant(decoder, `<a>${a}${b}${c}<b/></a>`), "a split changes the positions")
}

type Sized = "text" | "\r" | "&amp;" | "</b>" | "<!--c-->" | "<![CDATA[x]]y]]>" | "<"

export const limitIsSplitInvariant = (a: Sized, b: Sized, maxTokenSize: 4 | 17) => {
  const decoder = () => Xml.decodeString({ maxTokenSize })
  check(isSplitInvariant(decoder, `<a>${a}${b}</a>`), "a split changes the error")
}

export const namespacesAreSplitInvariant = (
  declaration: "" | " xmlns='u'" | " xmlns:p='u'" | " xmlns:p=''",
  attribute: "" | " q='1'" | " p:q='1'",
  child: "<b/>" | "<p:b/>" | "<p:b xmlns:p='v'/>" | "<p:b xmlns:p='v'></b>"
) => {
  const decoder = () => Xml.decodeString({ namespaces: "strict" })
  check(isSplitInvariant(decoder, `<a${declaration}${attribute}>${child}</a>`), "a split changes the names")
}

type Text = "a" | "&" | "<" | "]]>" | "\r" | "\n" | "\t" | "\"" | "'" | "é"

export const decodesWhatItEncodes = (attribute: Text, before: Text, after: Text) => {
  const events: Array<Xml.Event> = [
    { _tag: "StartElement", name: "a", attributes: { x: attribute, y: before + after } },
    { _tag: "Text", text: before + after },
    { _tag: "Comment", text: after === "]]>" ? "c" : after },
    { _tag: "Text", text: attribute },
    { _tag: "EndElement", name: "a" }
  ]
  // The decoder normalises line endings, which only references to them escape.
  const expected = JSON.stringify(events).replaceAll(`"Comment","text":"\\r"`, `"Comment","text":"\\n"`)
  const decoded = run(Xml.decodeString(), run(Xml.encodeString(), events).items)
  check(decoded.error === undefined && JSON.stringify(decoded.items) === expected, "the events change")
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
