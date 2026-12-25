// @heap 10000
// @mutant Optic.ts :: if (a === "Iso") return b => if (a === "Iso" || (a === "Lens" && b === "Prism")) return b
// @mutant Optic.ts :: a = op.set(a, sources[i]) => a = op.set(a, sources[0])
// @mutant Optic.ts :: if (Result.isSuccess(inner.getResult(as[i]))) idxs.push(i) => idxs.push(i)
// @mutant Optic.ts :: new PathNode([...last.path, ...node.path]) => new PathNode([...node.path, ...last.path])
import * as Equal from "effect/Equal"
import * as Optic from "effect/Optic"
import * as Result from "effect/Result"
import * as Schema from "effect/Schema"
import { check } from "../../src/World.ts"

// Equal hashes some values by a random number, which tla-ts can't read. One hash for them all changes no result.
Math.random = () => 0.5

interface Tree {
  readonly _tag: "A" | "B"
  readonly size: number
  readonly next?: Tree | undefined
  readonly list: ReadonlyArray<Tree>
  readonly box: { readonly deep: { readonly size: number; readonly other: number } }
}

type Step = "next" | "optional" | "first" | "tag" | "check" | "negate"
type Last = "size" | "next" | "found" | "list" | "pick" | "omit" | "deep" | "sizes"

const freeze = (tree: Tree): Tree => {
  Object.freeze(tree.list)
  return Object.freeze(tree)
}
const box = { deep: { size: 3, other: 4 } }
Object.freeze(box.deep)
Object.freeze(box)
const leaf = (_tag: "A" | "B", size: number): Tree => freeze({ _tag, size, list: [], box })
const small = [
  leaf("A", 1),
  leaf("B", 1),
  leaf("A", -1),
  freeze({ _tag: "A", size: 1, next: undefined, list: [], box })
]
const middle = [
  ...small,
  freeze({ _tag: "A", size: 1, next: leaf("B", 1), list: [leaf("A", 1), leaf("B", -1)], box }),
  freeze({ _tag: "B", size: -1, next: leaf("A", -1), list: [leaf("B", 1)], box })
]
/** The larger trees and a leaf in the place of `next` or first in `list`, too. */
const trees = [
  ...middle,
  ...[small[1], ...middle.slice(small.length)].flatMap((next): ReadonlyArray<Tree> => [
    freeze({ _tag: "A", size: 1, next, list: [leaf("B", 1)], box }),
    freeze({ _tag: "A", size: 1, list: [next, leaf("A", 1)], box })
  ])
]

const isPositive = Schema.makeFilter<Tree>((tree) => tree.size > 0)
const negate = (tree: Tree): Tree => freeze({ ...tree, size: -tree.size })

const extend = (optic: Optic.Optional<Tree, Tree>, step: Step): Optic.Optional<Tree, Tree> => {
  switch (step) {
    case "next":
      return optic.at("next").notUndefined()
    case "optional":
      return optic.optionalKey("next").notUndefined()
    case "first":
      return optic.key("list").at(0)
    case "tag":
      return optic.tag("A") as any
    case "check":
      return optic.check(isPositive)
    case "negate":
      return optic.compose(Optic.makeIso<Tree, Tree>(negate, negate))
  }
}

const finish = (optic: Optic.Optional<Tree, Tree>, last: Last): Optic.Optional<Tree, any> => {
  switch (last) {
    case "size":
      return optic.key("size")
    case "next":
      return optic.optionalKey("next")
    case "found":
      return optic.optionalKey("next").notUndefined()
    case "list":
      return optic.key("list")
    case "pick":
      return optic.pick(["size", "next"])
    case "omit":
      return optic.omit(["size", "next"])
    case "deep":
      return optic.key("box").key("deep").key("size")
    case "sizes":
      return (optic.key("list") as Optic.Traversal<Tree, Tree>).forEach((tree) => tree.check(isPositive).key("size"))
  }
}

const id: Optic.Optional<Tree, Tree> = Optic.id<Tree>()

/** What the optic can focus on in some source, so every value has the type of the focus. */
const focuses = (optic: Optic.Optional<Tree, any>, sources: ReadonlyArray<Tree>): ReadonlyArray<any> => {
  const found: Array<any> = []
  for (const source of sources) {
    const result = optic.getResult(source)
    if (Result.isSuccess(result) && !found.some((value) => Equal.equals(value, result.success))) {
      found.push(result.success)
    }
  }
  return found
}

/** Reading gives what was written, writing what was read changes nothing, and the last write wins. */
export const roundTrips = (first: Step, second: Step, last: Exclude<Last, "sizes">) => {
  const optic = finish(extend(extend(id, first), second), last)
  const values = focuses(optic, trees)
  for (const source of trees) {
    const focus = optic.getResult(source)
    if (Result.isFailure(focus)) {
      check(Result.isFailure(optic.replaceResult(values[0], source)), "replace succeeds without a focus")
      check(optic.replace(values[0], source) === source, "a replace without a focus changes the source")
      check(optic.modify(() => values[0])(source) === source, "a modify without a focus changes the source")
      continue
    }
    // `optionalKey` removes the key when it writes undefined, so a key that was there with undefined doesn't come back.
    if (last !== "next" || focus.success !== undefined) {
      check(Equal.equals(optic.replace(focus.success, source), source), "writing the focus back changes the source")
      check(Equal.equals(optic.modify((value) => value)(source), source), "modifying by identity changes the source")
    }
    for (const value of values) {
      const written = optic.replace(value, source)
      const again = optic.getResult(written)
      check(Result.isSuccess(again) && Equal.equals(again.success, value), "reading doesn't give what was written")
      check(Equal.equals(optic.modify(() => value)(source), written), "modify and replace disagree")
      check(Equal.equals(optic.replace(values[0], written), optic.replace(values[0], source)), "a write leaves a trace")
    }
  }
}

/** A chain of methods, and both ways to nest `compose`, are the same optic. */
export const compositionIsAssociative = (first: Step, second: Step, last: Last) => {
  const [a, b, c] = [extend(id, first), extend(id, second), finish(id, last)]
  const chain = finish(extend(extend(id, first), second), last)
  const others = [a.compose(b).compose(c), a.compose(b.compose(c)), Optic.id<Tree>().compose(chain)]
  const values = focuses(chain, trees)
  for (const source of trees) {
    const inner = Result.flatMap(
      Result.flatMap(a.getResult(source), (tree) => b.getResult(tree)),
      (tree) => c.getResult(tree)
    )
    for (const optic of [chain, ...others]) {
      const focus = optic.getResult(source)
      check(focus._tag === inner._tag, "a composition focuses where its parts don't")
      check(
        Result.isFailure(focus) || Result.isFailure(inner) || Equal.equals(focus.success, inner.success),
        "a composition reads something else than its parts"
      )
    }
    for (const value of values) {
      const written = chain.replace(value, source)
      for (const optic of others) {
        check(Equal.equals(optic.replace(value, source), written), "the nesting changes what is written")
      }
    }
  }
}

/** A traversal reads and changes the elements that its inner optic focuses on, in order, and no others. */
export const traversalTouchesItsElements = (first: Step, inner: Step) => {
  const list = extend(id, first).key("list") as Optic.Traversal<Tree, Tree>
  const element = extend(id, inner).key("size")
  const traversal = list.forEach((tree) => extend(tree, inner).key("size"))
  for (const source of trees) {
    const elements = list.getResult(source)
    if (Result.isFailure(elements)) {
      check(traversal.modifyAll((size) => size + 1)(source) === source, "modifyAll without a focus changes the source")
      check(Optic.getAll(traversal)(source).length === 0, "getAll without a focus isn't empty")
      continue
    }
    const sizes = elements.success.flatMap((tree) => {
      const size = element.getResult(tree)
      return Result.isSuccess(size) ? [size.success] : []
    })
    check(Equal.equals(Optic.getAll(traversal)(source), sizes), "getAll gives other elements")
    const expected = list.replace(elements.success.map(element.modify((size) => size + 1)), source)
    check(Equal.equals(traversal.modifyAll((size) => size + 1)(source), expected), "modifyAll changes other elements")
    check(Result.isFailure(traversal.replaceResult([...sizes, 7], source)), "a replacement of another length succeeds")
    check(traversal.replace([...sizes, 7], source) === source, "a replacement of another length changes the source")
  }
}

/** The kinds: `get` of a lens and `set` of a prism need no result and no source. */
export const kindsAreKept = (first: "tag" | "check" | "negate", second: "tag" | "check" | "negate", size: number) => {
  const prism = extend(extend(id, first), second) as Optic.Prism<Tree, Tree>
  const lens = Optic.id<Tree>().compose(Optic.makeIso<Tree, Tree>(negate, negate)).key("size")
  for (const source of trees) {
    const focus = prism.getResult(source)
    if (Result.isSuccess(focus)) check(Equal.equals(prism.set(focus.success), source), "set(get(s)) isn't s")
    check(lens.get(source) === -source.size, "the lens reads another value")
    check(lens.get(lens.replace(size, source)) === size, "the lens doesn't read what it wrote")
  }
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
