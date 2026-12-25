// @mutant String.ts :: char0.charCodeAt(0) === CR && => char0.charCodeAt(0) === LF &&
// @mutant String.ts :: return code === CR || code === LF => return code === LF
// @mutant String.ts :: if (!this.stripped) { => if (this.stripped) {
// @mutant String.ts :: return this.index >= this.length => return this.index > this.length
import * as String from "effect/String"

const codes = [97, 13, 10]

const longer = (texts: ReadonlyArray<ReadonlyArray<number>>) =>
  texts.flatMap((text) => codes.map((code) => [...text, code]))
const lengths: Array<ReadonlyArray<ReadonlyArray<number>>> = [[[]]]
for (let i = 0; i < 4; i++) lengths.push(longer(lengths[i]))
const texts: ReadonlyArray<ReadonlyArray<number>> = [
  ...lengths.flat(),
  [98, 97, 10, 13, 10],
  [13, 13, 10, 97, 98]
]

const toText = (text: ReadonlyArray<number>) => text.map((code) => globalThis.String.fromCharCode(code)).join("")
const toCodes = (text: string): ReadonlyArray<number> => Array.from(text, (c) => c.charCodeAt(0))

let current = 0
let lines = String.linesIterator(toText(texts[0]))
let pieces = String.linesWithSeparators(toText(texts[0]))
let line = ""
let piece = ""
let out = ""
let done = false

/**
 * Takes the next line of both iterators, or goes on to the next text.
 *
 * @fair
 */
export const next = () => {
  if (done) {
    if (current + 1 >= texts.length) return
    current++
    lines = String.linesIterator(toText(texts[current]))
    pieces = String.linesWithSeparators(toText(texts[current]))
    line = piece = out = ""
    done = false
    return
  }
  const left = lines.next()
  const right = pieces.next()
  if (left.done === true || right.done === true) {
    done = left.done === right.done
    return
  }
  line = left.value
  piece = right.value
  out += piece
}

/** @refines ./Lines.tla */
export const refinesLines = () => ({
  text: texts[current],
  index: out.length,
  line: toCodes(line),
  piece: toCodes(piece),
  out: toCodes(out),
  done
})
