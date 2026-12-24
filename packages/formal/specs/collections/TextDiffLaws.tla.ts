// @mutant TextDiff.ts :: let x = k === -d || (k !== d && vf[offset + k - 1] < vf[offset + k + 1]) => let x = k === -d || (k !== d && vf[offset + k - 1] > vf[offset + k + 1])
// @mutant TextDiff.ts :: changes[end].a0 - changes[end - 1].a1 <= 2 * context) end++ => changes[end].a0 - changes[end - 1].a1 < 2 * context) end++
// @mutant TextDiff.ts :: if (block.a > i) out.push({ _tag: "Delete", items: a.slice(i, block.a) }) => if (block.a > i + 1) out.push({ _tag: "Delete", items: a.slice(i, block.a) })
import * as Result from "effect/Result"
import * as TextDiff from "effect/TextDiff"
import { check } from "../../src/World.ts"

const same = (actual: unknown, expected: unknown) => JSON.stringify(actual) === JSON.stringify(expected)

/** Every sequence with at most `length` of the first `count` numbers. */
const sequences = (count: number, length: number): Array<Array<number>> => {
  const found: Array<Array<number>> = [[]]
  for (let index = 0; index < found.length; index++) {
    if (found[index].length === length) continue
    for (let item = 0; item < count; item++) found.push([...found[index], item])
  }
  return found
}

/** Pairs that differ only in the names of the items are the same to a diff. This holds for one of them. */
const isNamedInOrder = (before: ReadonlyArray<number>, after: ReadonlyArray<number>) => {
  let next = 0
  for (const item of before) {
    if (item > next) return false
    if (item === next) next++
  }
  for (const item of after) {
    if (item > next) return false
    if (item === next) next++
  }
  return true
}

/** The length of the longest common subsequence, by its definition through the first items. */
const common = (before: ReadonlyArray<number>, after: ReadonlyArray<number>) => {
  const width = after.length + 1
  const lengths = new Array<number>((before.length + 1) * width).fill(0)
  for (let i = before.length - 1; i >= 0; i--) {
    for (let j = after.length - 1; j >= 0; j--) {
      lengths[i * width + j] = before[i] === after[j]
        ? lengths[(i + 1) * width + j + 1] + 1
        : Math.max(lengths[(i + 1) * width + j], lengths[i * width + j + 1])
    }
  }
  return lengths[0]
}

const checkScript = (before: ReadonlyArray<number>, after: ReadonlyArray<number>, maxEdits: number | undefined) => {
  const edits = TextDiff.diff(before, after, { maxEdits })
  const least = before.length + after.length - 2 * common(before, after)
  let size = 0
  edits.forEach((edit, index) => {
    const last = index === 0 ? undefined : edits[index - 1]._tag
    check(edit.items.length > 0 && edit._tag !== last, "each run is as long as it can be")
    check(!(edit._tag === "Delete" && last === "Insert"), "deletions come before insertions")
    if (edit._tag !== "Equal") size += edit.items.length
  })
  check(same(TextDiff.apply(before, edits), Result.succeed(after)), "the script turns before into after")
  if (maxEdits === undefined || maxEdits >= least) check(size === least, "the script has the fewest edits")
  const inverse = TextDiff.invert(edits)
  check(same(TextDiff.apply(after, inverse), Result.succeed(before)), "the inverse turns after into before")
  check(same(TextDiff.invert(inverse), edits), "the inverse of the inverse is the script")
}

/** Every two sequences with at most four items of three kinds. */
export const diffs = (maxEdits: undefined | 0 | 2) => {
  const all = sequences(3, 4)
  for (const before of all) {
    for (const after of all) if (isNamedInOrder(before, after)) checkScript(before, after, maxEdits)
  }
}

const splitLines = (text: string) => {
  const lines = text.split("\n").map((line) => `${line}\n`)
  const last = lines.pop()!.slice(0, -1)
  return last === "" ? lines : [...lines, last]
}

/** Applies a unified diff the way `patch` reads it, and fails where the text or a line number is not what it says. */
const patch = (before: string, diff: string): string => {
  const source = splitLines(before)
  const rows = diff.split("\n")
  const target: Array<string> = []
  let position = 0
  let row = 0
  const range = (text: string) => {
    const [start, count = "1"] = text.slice(1).split(",")
    return count === "0" ? { start: Number(start), count: 0 } : { start: Number(start) - 1, count: Number(count) }
  }
  while (row < rows.length - 1) {
    const [open, from, to, close] = rows[row++].split(" ")
    check(open === "@@" && close === "@@", "a hunk has a header")
    const old = range(from)
    const next = range(to)
    while (position < old.start) target.push(source[position++])
    check(position === old.start && target.length === next.start, "a hunk begins where its header says")
    while (position < old.start + old.count || target.length < next.start + next.count) {
      const sign = rows[row][0]
      let line = `${rows[row++].slice(1)}\n`
      if (rows[row] === "\\ No newline at end of file") {
        line = line.slice(0, -1)
        row++
      }
      if (sign !== "+") check(source[position++] === line, "a hunk shows the lines of the text")
      if (sign !== "-") target.push(line)
    }
  }
  while (position < source.length) target.push(source[position++])
  return target.join("")
}

const checkText = (before: string, after: string, context: number) => {
  const edits = TextDiff.lines(before, after)
  check(same(TextDiff.applyText(before, edits), Result.succeed(after)), "applyText")
  check(same(TextDiff.applyText(after, TextDiff.invert(edits)), Result.succeed(before)), "applyText of the inverse")
  const unified = TextDiff.unified(edits, { context })
  check((unified === "") === (before === after), "only equal texts have no hunks")
  check(patch(before, unified) === after, "the unified diff turns before into after")
}

/** Every two texts of at most three lines, with and without a break at the end. */
export const texts = (context: 0 | 1) => {
  const all = sequences(2, 3).flatMap((lines) => {
    const text = lines.map((line) => "ab"[line]).join("\n")
    return text === "" ? [""] : [text, `${text}\n`]
  })
  for (const before of all) for (const after of all) checkText(before, after, context)
}

/** One changed line in each of two places, so hunks touch, overlap or stay apart. */
export const hunks = () => {
  for (let gap = 0; gap <= 6; gap++) {
    for (let start = 0; start <= 3; start++) {
      const line = (index: number) => `${index}\n`
      const between = Array.from({ length: gap }, (_, index) => line(index)).join("")
      const head = Array.from({ length: start }, (_, index) => `h${index}\n`).join("")
      for (const [first, second] of [["x\n", ""], ["", "x\n"], ["x\n", "y\n"]]) {
        const before = `${head}${first}${between}${second}end\n`
        const after = `${head}${second}${between}${first}end\n`
        for (const context of [0, 1, 2]) checkText(before, after, context)
        const found = TextDiff.hunks(TextDiff.lines(before, after), { context: 1 })
        if (gap > 0) check(found.length === (gap <= 2 ? 1 : 2), "changes whose context touches share a hunk")
      }
    }
  }
}

/** The ranges mark exactly what is left when the unmarked parts agree. A pair of surrogates stays whole. */
export const marksRanges = () => {
  const words = sequences(3, 3).map((word) => word.map((letter) => ["a", "b", "\u{1F600}"][letter]).join(""))
  for (const before of words) {
    for (const after of words) {
      if (before === after) continue
      const [hunk] = TextDiff.hunks(TextDiff.lines(`${before}\n`, `${after}\n`), { inline: true })
      const rest = hunk.lines.map((line) => {
        let text = line.text
        for (const [start, end] of line.ranges!.toReversed()) {
          check(start < end && text.slice(start, end).isWellFormed(), "a range holds whole code points")
          text = text.slice(0, start) + text.slice(end)
        }
        return text
      })
      check(hunk.lines.length === 2 && rest[0] === rest[1], "the unmarked parts are the same")
    }
  }
}

export const rejects = () => {
  const edits = TextDiff.diff([1, 2, 3], [1, 3])
  check(Result.isFailure(TextDiff.apply([1, 2], edits)), "apply fails when the script takes more than there is")
  check(Result.isFailure(TextDiff.apply([1, 2, 3, 4], edits)), "apply fails when the script leaves something")
  const text = TextDiff.lines("a\nb\n", "a\n")
  check(Result.isFailure(TextDiff.applyText("a\nc\n", text)), "applyText fails for another text")
  check(Result.isFailure(TextDiff.applyText("a\nb\nc\n", text)), "applyText fails for a longer text")
}
