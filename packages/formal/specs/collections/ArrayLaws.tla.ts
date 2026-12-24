// @mutant Array.ts :: return appendAll(s, f) => return appendAll(f, s)
// @mutant Array.ts :: { length: input.length - (size - 1) }, => { length: input.length - size },
// @mutant Array.ts :: [prepend(self.slice(1, _n), headNonEmpty(self)), self.slice(_n)] => [prepend(self.slice(1, _n), headNonEmpty(self)), self.slice(_n + 1)]
import * as Array_ from "effect/Array"
import * as Equal from "effect/Equal"
import * as Option from "effect/Option"
import * as Order from "effect/Order"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

const same = (actual: unknown, expected: unknown) => JSON.stringify(actual) === JSON.stringify(expected)

const arraysOf = (elements: ReadonlyArray<number>, length: number): Array<Array<number>> => {
  const found: Array<Array<number>> = [[]]
  for (let index = 0, end = 1, first = 0; index < length; index++) {
    for (end = found.length; first < end; first++) {
      for (const element of elements) found.push([...found[first], element])
    }
  }
  return found
}

/** The elements only matter for the operations that look at them, so these arrays have all lengths and no repeats. */
const lengths = [0, 1, 2, 3, 4, 5].map((length) => [10, 11, 12, 13, 14].slice(0, length))
const counts = [
  Number.NEGATIVE_INFINITY,
  -7,
  -2,
  -1,
  -0.5,
  0,
  0.5,
  1,
  1.5,
  2,
  3,
  4,
  5,
  6,
  7,
  Number.POSITIVE_INFINITY,
  Number.NaN
]

const count = (value: number) => value >= 1 ? Math.floor(value) : 0

/** The parts put together give the array back, and only a last part is short. */
export const cuts = () => {
  for (const self of lengths) {
    for (const value of counts) {
      const size = count(value)
      const [before, from] = Array_.splitAt(self, value)
      check(same([...before, ...from], self) && before.length === Math.min(size, self.length), "splitAt")
      check(same(Array_.take(self, value), before) && same(Array_.drop(self, value), from), "take and drop")
      const end = self.length - Math.min(size, self.length)
      check(same(Array_.takeRight(self, value), self.slice(end)), "takeRight")
      check(same(Array_.dropRight(self, value), self.slice(0, end)), "dropRight")
      const chunks = Array_.chunksOf(self, value)
      const positive = Math.max(size, 1)
      check(same(chunks.flat(), self), "chunksOf keeps the elements")
      check(chunks.every((chunk, index) => index === chunks.length - 1 || chunk.length === positive), "full chunks")
      check(chunks.every((chunk) => chunk.length > 0 && chunk.length <= positive), "no empty chunk")
      const parts = Array_.split(self, value)
      check(same(parts.flat(), self) && parts.length <= positive, "split gives at most this many parts")
      check(parts.every((part) => part.length > 0 && part.length <= parts[0].length), "split")
      const windows = Array_.window(self, value)
      check(windows.length === (size === 0 ? 0 : Math.max(self.length - size + 1, 0)), "window")
      check(windows.every((window, index) => same(window, self.slice(index, index + size))), "windows slide by one")
      if (Array_.isReadonlyArrayNonEmpty(self)) {
        const [first, rest] = Array_.splitAtNonEmpty(self, value)
        check(same([...first, ...rest], self) && first.length === Math.min(positive, self.length), "splitAtNonEmpty")
      }
      if (size > 9) continue
      const padded = Array_.pad(self, value, 0)
      check(padded.length === size && padded.every((element, index) => element === (self[index] ?? 0)), "pad")
      check(same(Array_.makeBy(value, (index) => index), [0, 1, 2, 3, 4, 5, 6].slice(0, positive)), "makeBy")
      check(same(Array_.replicate("a", value), "aaaaaaa".slice(0, positive).split("")), "replicate")
    }
  }
}

/** The element at `index` moves to `index + steps`, around the end. */
export const rotates = () => {
  for (const self of lengths) {
    for (const steps of [-11, -6, -3, -2, -1, -0.4, 0, 0.4, 1, 1.6, 2, 3, 4, 5, 9]) {
      const rotated = Array_.rotate(self, steps)
      check(rotated !== self && rotated.length === self.length, "rotate makes a new array")
      const shift = Math.round(steps) + 5 * 4 * 3
      check(self.every((element, index) => rotated[(index + shift) % self.length] === element), "rotate")
      check(same(Array_.rotate(rotated, -Math.round(steps)), self), "rotating back gives the array")
    }
  }
}

export const indexes = () => {
  for (const self of lengths) {
    for (const value of counts) {
      const index = Math.floor(value)
      const isIn = index >= 0 && index < self.length
      const { replaced, without } = { replaced: self.slice(), without: self.slice() }
      if (isIn) {
        replaced[index] = -1
        without.splice(index, 1)
      }
      check(same(Option.toArray(Array_.get(self, value)), isIn ? [self[index]] : []), "get")
      check(same(Option.toArray(Array_.replace(self, value, -1)), isIn ? [replaced] : []), "replace")
      const modified = Array_.modify(self, value, (element) => element - self[index] - 1)
      check(same(Option.toArray(modified), isIn ? [replaced] : []), "modify")
      const removed = Array_.remove(self, value)
      check(removed !== self && same(removed, without), "remove copies an array without the index")
      const inserted = Array_.insertAt(self, value, -1)
      check(Option.isSome(inserted) === (isIn || index === self.length), "insertAt takes the end too")
      if (Option.isSome(inserted)) {
        check(
          inserted.value[index] === -1 && same(Array_.remove(inserted.value, index), self),
          "remove undoes insertAt"
        )
      }
    }
    check(same(self, [10, 11, 12, 13, 14].slice(0, self.length)), "the array itself stays")
  }
}

const isOdd = (element: number) => element % 2 === 1
const sameParity = (self: number, that: number) => isOdd(self) === isOdd(that)
const isSorted = (array: ReadonlyArray<number>) =>
  array.every((element, index) => index === 0 || array[index - 1] <= element)

export const selects = () => {
  for (const self of arraysOf([1, 2, 3], 4)) {
    const first = self.findIndex(isOdd)
    const last = self.findLastIndex(isOdd)
    check(Option.getOrElse(Array_.findFirstIndex(self, isOdd), () => -1) === first, "findFirstIndex")
    check(Option.getOrElse(Array_.findLastIndex(self, isOdd), () => -1) === last, "findLastIndex")
    check(Option.getOrUndefined(Array_.findFirst(self, isOdd)) === self[first], "findFirst")
    check(Option.getOrUndefined(Array_.findLast(self, isOdd)) === self[last], "findLast")
    const end = self.findIndex((element) => !isOdd(element))
    const prefix = end === -1 ? self.length : end
    check(same(Array_.span(self, isOdd), [self.slice(0, prefix), self.slice(prefix)]), "span")
    check(same(Array_.takeWhile(self, isOdd), self.slice(0, prefix)), "takeWhile")
    check(same(Array_.dropWhile(self, isOdd), self.slice(prefix)), "dropWhile")
    check(same(Array_.splitWhere(self, (element) => !isOdd(element)), Array_.span(self, isOdd)), "splitWhere")
    const [passes, fails] = Array_.partition(self, (x, index) => isOdd(x) ? Result.succeed(index) : Result.fail(index))
    check([...passes, ...fails].sort().join() === self.map((_, index) => index).join(), "partition keeps every element")
    check(
      passes.every((index) => isOdd(self[index])) && isSorted(passes) && isSorted(fails),
      "partition keeps the order"
    )
    check(same(Array_.filter(self, isOdd), passes.map((index) => self[index])), "filter")
    check(Array_.countBy(self, isOdd) === passes.length, "countBy")
    const distinct = Array_.dedupe(self)
    check(same(distinct, self.filter((element, index) => self.indexOf(element) === index)), "dedupe keeps the first")
    const adjacent = Array_.dedupeAdjacent(self)
    check(same(adjacent, self.filter((element, index) => index === 0 || self[index - 1] !== element)), "dedupeAdjacent")
    if (Array_.isReadonlyArrayNonEmpty(self)) {
      const groups = Array_.group(self)
      check(same(groups.flat(), self) && same(groups.map(([element]) => element), adjacent), "group")
      check(groups.every((group) => group.every((element) => element === group[0])), "a group has equal elements")
      const parities = Array_.groupWith(self, sameParity)
      check(same(parities.flat(), self), "groupWith")
      check(parities.every((group) => group.every((element) => sameParity(element, group[0]))), "groupWith")
      check(parities.every((group, index) => index === 0 || !sameParity(group[0], parities[index - 1][0])), "groupWith")
      check(Array_.min(self, Order.Number) === Math.min(...self), "min")
      check(Array_.max(self, Order.Number) === Math.max(...self), "max")
    }
    const grouped = Array_.groupBy(self, (element) => element === 1 ? "__proto__" : "b")
    check(same(Object.hasOwn(grouped, "__proto__") ? grouped["__proto__"] : [], self.filter((x) => x === 1)), "groupBy")
    check(same(grouped.b ?? [], self.filter((x) => x !== 1)), "groupBy")
  }
}

/** Sorting is stable: equal keys keep their order. */
export const sorts = () => {
  for (const self of arraysOf([0, 1, 10, 11], 4)) {
    const sorted = Array_.sort(self, Order.Number)
    check(isSorted(sorted) && same(Array_.sort(sorted, Order.Number), sorted), "sort")
    const byOrder = Array_.sortWith(self.map((key, index) => ({ key, index })), ({ key }) => key % 10, Order.Number)
    const isStable = byOrder.every(({ index, key }, at) =>
      at === 0 || byOrder[at - 1].key % 10 < key % 10 ||
      (byOrder[at - 1].key % 10 === key % 10 && byOrder[at - 1].index < index)
    )
    check(byOrder.length === self.length && isStable, "sortWith is stable")
    const lexicographic = Array_.sortBy(
      Order.mapInput(Order.Number, (element: number) => element % 10),
      Order.mapInput(Order.Number, (element: number) => -element)
    )(self)
    check(same(lexicographic, self.toSorted((x, y) => x % 10 - y % 10 || y - x)), "sortBy")
  }
}

export const combines = () => {
  const arrays = arraysOf([0, 1, 2], 3)
  for (const self of arrays) {
    for (const that of arrays) {
      check(same(Array_.appendAll(self, that), self.concat(that)), "appendAll")
      const zipped = Array_.zip(self, that)
      const size = Math.min(self.length, that.length)
      check(zipped.length === size && same(Array_.unzip(zipped), [self.slice(0, size), that.slice(0, size)]), "unzip")
      check(same(Array_.intersection(self, that), self.filter((element) => that.includes(element))), "intersection")
      check(same(Array_.difference(self, that), self.filter((element) => !that.includes(element))), "difference")
      if (new Set(self).size === self.length && new Set(that).size === that.length) {
        check(same(Array_.union(self, that), [...new Set([...self, ...that])]), "union of distinct elements")
      }
      check(same(Array_.cartesian(self, that), self.flatMap((x) => that.map((y) => [x, y]))), "cartesian")
      const order = Array_.makeOrder(Order.Number)(self, that)
      const at = self.findIndex((element, index) => index >= that.length || element !== that[index])
      const expected = at === -1
        ? Math.sign(self.length - that.length)
        : at >= that.length
        ? 1
        : self[at] < that[at]
        ? -1
        : 1
      check(order === expected, "makeOrder is the dictionary order")
      check(Array_.makeEquivalence(Equal.asEquivalence<number>())(self, that) === same(self, that), "makeEquivalence")
    }
  }
}

export const folds = () => {
  const write = (state: string, element: number, index = -1) => `${state}(${element}:${index})`
  for (const self of lengths) {
    const all = self.map((element, index) => `(${element}:${index})`)
    check(Array_.reduce(self, "", write) === all.join(""), "reduce")
    check(Array_.reduceRight(self, "", write) === all.toReversed().join(""), "reduceRight")
    const prefixes = Array_.scan(self, "", (state, element) => write(state, element))
    check(
      same(prefixes, [0, ...self].map((_, end) => self.slice(0, end).map((element) => `(${element}:-1)`).join(""))),
      "scan keeps every state"
    )
    const suffixes = Array_.scanRight(self, "", (state, element) => write(state, element))
    check(
      same(
        suffixes,
        [0, ...self].map((_, start) => self.slice(start).toReversed().map((element) => `(${element}:-1)`).join(""))
      ),
      "scanRight keeps every state"
    )
    const [last, states] = Array_.mapAccum(self, 0, (sum, element, index) => [sum + element, [sum, index]])
    check(last === self.reduce((sum, element) => sum + element, 0), "mapAccum")
    check(states.every(([sum, index], at) => index === at && sum === 10 * at + at * (at - 1) / 2), "mapAccum")
    const separated = Array_.intersperse(self, 0)
    check(separated.length === Math.max(self.length * 2 - 1, 0), "intersperse")
    check(separated.every((element, index) => element === (index % 2 === 1 ? 0 : self[index / 2])), "intersperse")
    check(same(Array_.extend(self, (suffix) => suffix), self.map((_, index) => self.slice(index))), "extend")
    check(same(Array_.reverse(self), self.toReversed()), "reverse")
    check(same(Array_.range(0, self.length), [0, 1, 2, 3, 4, 5].slice(0, self.length + 1)), "range has both ends")
    check(
      same(
        Array_.unfold(0, (index) => index < self.length ? Option.some([self[index], index + 1]) : Option.none()),
        self
      ),
      "unfold"
    )
  }
}
