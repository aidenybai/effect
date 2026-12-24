// @mutant Chunk.ts :: const nl = makeChunk({ _tag: "IConcat", left: self.left, right: self.right.left }) => const nl = makeChunk({ _tag: "IConcat", left: self.right.left, right: self.left })
// @mutant Chunk.ts :: : getUnchecked(self.right, i - self.left.length) => : getUnchecked(self.right, i)
// @mutant Chunk.ts :: [take(self, _n), drop(self, _n)] => [take(self, _n), drop(self, n)]
import * as Chunk from "effect/Chunk"
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as Option from "effect/Option"
import * as Order from "effect/Order"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"
import { peek, same } from "./chunkSupport.ts"

type Elements = Array<0 | 1 | 2>
type Backing = "array" | "slice" | "tree" | "flattened tree"

/** Every tree of concatenations with `count` leaves, where the leaves are `first`, `first + 1` and so on. */
const trees = (count: number, first: number): Array<Chunk.Chunk<number>> => {
  if (count === 1) return [Chunk.of(first)]
  const found: Array<Chunk.Chunk<number>> = []
  for (let size = 1; size < count; size++) {
    for (const left of trees(size, first)) {
      for (const right of trees(count - size, first + size)) {
        // appendAll balances what it makes, so this is the one way to a tree of any other shape.
        found.push(Object.assign(Object.create(Object.getPrototypeOf(left)), {
          backing: { _tag: "IConcat", left, right },
          length: count,
          depth: 1 + Math.max(left.depth, right.depth),
          left,
          right
        }))
      }
    }
  }
  return found
}

const numbers = (first: number, count: number) => Array.from({ length: count }, (_, index) => first + index)

/** Any two trees with up to eight leaves join, which takes appendAll through each of its rotations. */
export const joinsTrees = () => {
  for (let size = 1; size <= 7; size++) {
    for (let other = 1; size + other <= 8; other++) {
      const rights = trees(other, size)
      for (const left of trees(size, 0)) {
        for (const right of rights) {
          check(same(peek(Chunk.appendAll(left, right)), numbers(0, size + other)), "appendAll joins the elements")
        }
      }
    }
  }
}

export const cutsTrees = () => {
  for (let size = 1; size <= 6; size++) {
    const elements = numbers(0, size)
    for (const tree of trees(size, 0)) {
      check(same(peek(Chunk.reverse(tree)), elements.toReversed()), "reverse")
      for (let count = -1; count <= size + 1; count++) {
        const at = Math.max(count, 0)
        check(same(peek(Chunk.take(tree, count)), elements.slice(0, at)), "take")
        check(same(peek(Chunk.drop(tree, count)), elements.slice(at)), "drop")
        check(same(peek(Chunk.takeRight(tree, count)), at === 0 ? [] : elements.slice(-at)), "takeRight")
        check(same(peek(Chunk.dropRight(tree, count)), at === 0 ? elements : elements.slice(0, -at)), "dropRight")
        check(same(Option.toArray(Chunk.get(tree, count)), count < 0 ? [] : elements.slice(count, count + 1)), "get")
      }
    }
  }
}

const make = (elements: ReadonlyArray<number>, backing: Backing): Chunk.Chunk<number> => {
  switch (backing) {
    case "array":
      return Chunk.fromIterable([...elements])
    case "slice":
      return Chunk.take(Chunk.drop(Chunk.fromIterable([7, 7, ...elements, 7]), 2), elements.length)
    default: {
      const tree = elements.reduce((chunk, element) => Chunk.append(chunk, element), Chunk.empty<number>())
      if (backing === "flattened tree") Chunk.toReadonlyArray(tree)
      return tree
    }
  }
}

/** tla-ts takes a minute to report a failure of an action with parameters, and seconds for this one. */
export const largest = () => {
  agreesWithArray([2, 1, 1], "tree")
  agreesWithArray([0, 2, 0], "slice")
  combines([0, 1, 0], [1, 2], "tree")
}

const isOdd = (element: number) => element % 2 === 1

/** Whatever keeps the elements, each operation does what its twin does to an array. */
export const agreesWithArray = (elements: Elements, backing: Backing) => {
  const agrees = (actual: Chunk.Chunk<unknown>, expected: ReadonlyArray<unknown>, operation: string) =>
    check(Chunk.size(actual) === expected.length && same(actual, expected), operation)
  // Each read starts from new nodes, because reading a chunk replaces them.
  const self = () => make(elements, backing)
  agrees(self(), elements, "iteration")
  agrees(Chunk.map(self(), (element, index) => element * 3 + index), elements.map((x, i) => x * 3 + i), "map")
  agrees(Chunk.filter(self(), isOdd), elements.filter(isOdd), "filter")
  agrees(
    Chunk.filterMap(self(), (element, index) => isOdd(element) ? Result.succeed(index) : Result.failVoid),
    elements.flatMap((element, index) => isOdd(element) ? [index] : []),
    "filterMap"
  )
  agrees(
    Chunk.compact(Chunk.map(self(), (element) => isOdd(element) ? Option.some(element) : Option.none())),
    elements.filter(isOdd),
    "compact"
  )
  const repeat = (element: number) => Array.from({ length: element }, () => element)
  agrees(Chunk.flatMap(self(), (element) => Chunk.fromIterable(repeat(element))), elements.flatMap(repeat), "flatMap")
  agrees(
    Chunk.flatten(Chunk.map(self(), (element) => make(repeat(element), backing))),
    elements.flatMap(repeat),
    "flatten"
  )
  const end = elements.findIndex((element) => !isOdd(element))
  const prefix = end === -1 ? elements.length : end
  agrees(Chunk.takeWhile(self(), isOdd), elements.slice(0, prefix), "takeWhile")
  agrees(Chunk.dropWhile(self(), isOdd), elements.slice(prefix), "dropWhile")
  agrees(
    Chunk.filterMapWhile(self(), (element) => isOdd(element) ? Result.succeed(element + 1) : Result.failVoid),
    elements.slice(0, prefix).map((element) => element + 1),
    "filterMapWhile"
  )
  const [before, from] = Chunk.splitWhere(self(), (element) => !isOdd(element))
  agrees(before, elements.slice(0, prefix), "splitWhere")
  agrees(from, elements.slice(prefix), "splitWhere")
  agrees(Chunk.sort(self(), Order.Number), elements.toSorted((x, y) => x - y), "sort")
  agrees(
    Chunk.sortWith(self(), (element) => -element, Order.Number),
    elements.toSorted((x, y) => y - x),
    "sortWith"
  )
  agrees(Chunk.dedupe(self()), [...new Set(elements)], "dedupe")
  agrees(Chunk.dedupeAdjacent(self()), elements.filter((x, i) => i === 0 || elements[i - 1] !== x), "dedupeAdjacent")
  agrees(Chunk.reverse(self()), elements.toReversed(), "reverse")
  const [odd, even] = Chunk.partition(self(), (x) => isOdd(x) ? Result.succeed(x) : Result.fail(x))
  agrees(odd, elements.filter(isOdd), "partition passes")
  agrees(even, elements.filter((element) => !isOdd(element)), "partition fails")
  const [total, sums] = Chunk.mapAccum(self(), 0, (sum, element) => [sum + element, sum])
  check(total === elements.reduce<number>((sum, element) => sum + element, 0), "mapAccum ends with the last state")
  agrees(sums, elements.map((_, index) => elements.slice(0, index).reduce<number>((x, y) => x + y, 0)), "mapAccum")
  check(Chunk.reduce(self(), "", (all, element) => all + element) === elements.join(""), "reduce")
  check(
    Chunk.reduceRight(self(), "", (all, element) => all + element) === elements.toReversed().join(""),
    "reduceRight"
  )
  check(Chunk.join(Chunk.map(self(), String), "-") === elements.join("-"), "join")
  check(Chunk.some(self(), isOdd) === elements.some(isOdd), "some")
  check(Chunk.every(self(), isOdd) === elements.every(isOdd), "every")
  check(Chunk.contains(self(), 1) === elements.includes(1), "contains")
  const atMost = (option: Option.Option<unknown>, expected: ReadonlyArray<unknown>, operation: string) =>
    check(same(Option.toArray(option), expected), operation)
  atMost(Chunk.head(self()), elements.slice(0, 1), "head")
  atMost(Chunk.last(self()), elements.slice(-1), "last")
  atMost(Chunk.findFirst(self(), isOdd), elements.filter(isOdd).slice(0, 1), "findFirst")
  atMost(Chunk.findLast(self(), isOdd), elements.filter(isOdd).slice(-1), "findLast")
  atMost(Chunk.findFirstIndex(self(), isOdd), [elements.findIndex(isOdd)].filter((x) => x >= 0), "findFirstIndex")
  atMost(Chunk.findLastIndex(self(), isOdd), [elements.findLastIndex(isOdd)].filter((x) => x >= 0), "findLastIndex")
  atMost(Option.map(Chunk.tail(self()), Chunk.toArray), elements.length === 0 ? [] : [elements.slice(1)], "tail")
  for (let index = -1; index <= elements.length; index++) {
    const isInside = index >= 0 && index < elements.length
    agrees(Chunk.remove(self(), index), elements.filter((_, other) => other !== index), "remove")
    atMost(
      Option.map(Chunk.replace(self(), index, 9), Chunk.toArray),
      isInside ? [elements.with(index, 9 as 0)] : [],
      "replace"
    )
  }
  if (elements.length > 0) {
    const [start, rest] = Chunk.splitNonEmptyAt(self() as Chunk.NonEmptyChunk<number>, 0)
    agrees(start, elements.slice(0, 1), "splitNonEmptyAt takes at least one element")
    agrees(rest, elements.slice(1), "splitNonEmptyAt takes at least one element")
  }
  for (let count = 1; count <= 4; count++) {
    const parts = Array.from(
      { length: Math.ceil(elements.length / count) },
      (_, index) => elements.slice(index * count, (index + 1) * count)
    )
    agrees(Chunk.map(Chunk.chunksOf(self(), count), Chunk.toArray), parts, "chunksOf")
    const groups = Array.from(Chunk.split(self(), count), Chunk.toArray)
    check(same(groups.flat(), elements) && groups.length <= count, "split makes at most `count` groups")
    if (elements.length === 0) continue
    const [start, rest] = Chunk.splitNonEmptyAt(self() as Chunk.NonEmptyChunk<number>, count)
    agrees(start, elements.slice(0, count), "splitNonEmptyAt")
    agrees(rest, elements.slice(count), "splitNonEmptyAt")
  }
}

export const combines = (left: Elements, right: Array<0 | 1 | 2>, backing: Backing) => {
  if (right.length > 2) return
  const self = () => make(left, backing)
  const that = () => make(right, "array")
  const isSame = same(left, right)
  check(Equal.equals(self(), that()) === isSame, "Equal compares the elements")
  if (isSame) check(Hash.hash(self()) === Hash.hash(that()), "equal chunks have equal hashes")
  const agrees = (actual: Chunk.Chunk<unknown>, expected: ReadonlyArray<unknown>, operation: string) =>
    check(Chunk.size(actual) === expected.length && same(actual, expected), operation)
  const pairs = left.slice(0, right.length).map((element, index) => [element, right[index]])
  agrees(Chunk.zip(self(), that()), pairs, "zip")
  agrees(Chunk.zipWith(self(), that(), (x, y) => x * 3 + y), pairs.map(([x, y]) => x * 3 + y), "zipWith")
  const [firsts, seconds] = Chunk.unzip(Chunk.zip(self(), that()))
  agrees(firsts, pairs.map(([x]) => x), "unzip")
  agrees(seconds, pairs.map(([, y]) => y), "unzip")
  agrees(Chunk.difference(self(), that()), left.filter((element) => !right.includes(element)), "difference")
  agrees(Chunk.intersection(self(), that()), left.filter((element) => right.includes(element)), "intersection")
  // The docs ask for inputs without duplicates.
  agrees(Chunk.union(Chunk.dedupe(self()), Chunk.dedupe(that())), [...new Set([...left, ...right])], "union")
}
