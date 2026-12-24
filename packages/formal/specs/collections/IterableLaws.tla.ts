// @mutant Iterable.ts :: nextResult = next => nextResult = undefined
// @mutant Iterable.ts :: return chunk.length === 0 ? { done: true, value: undefined } : { done: false, value: chunk } => return { done: true, value: undefined }
// @mutant Iterable.ts :: if (!isEquivalent(last, current)) { => if (isEquivalent(last, current)) {
import * as Array_ from "effect/Array"
import * as Iterable_ from "effect/Iterable"
import * as NonEmptyIterable from "effect/NonEmptyIterable"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

const arraysOf = (elements: ReadonlyArray<number>, length: number): Array<Array<number>> => {
  const found: Array<Array<number>> = [[]]
  for (let index = 0, end = 1, first = 0; index < length; index++) {
    for (end = found.length; first < end; first++) {
      for (const element of elements) found.push([...found[first], element])
    }
  }
  return found
}

/** An iterator that fails when somebody reads on after its end. */
const strict = <A>(elements: ReadonlyArray<A>): Iterable<A> => ({
  [Symbol.iterator]() {
    let index = 0
    return {
      next() {
        if (index < elements.length) return { done: false, value: elements[index++] }
        check(index++ === elements.length, "nothing reads an iterator after its end")
        return { done: true, value: undefined }
      }
    }
  }
})

/** The second read finds what the first one found, because no state is shared between the iterators. */
const gives = (actual: Iterable<unknown>, expected: ReadonlyArray<unknown>, operation: string) => {
  const text = JSON.stringify(expected)
  check(JSON.stringify(Array.from(actual)) === text, operation)
  check(JSON.stringify(Array.from(actual)) === text, `${operation}, read again`)
}

const isOdd = (element: number) => element % 2 === 1
const sameParity = (self: number, that: number) => isOdd(self) === isOdd(that)
const keepOdd = (element: number, index: number) => isOdd(element) ? Result.succeed(index) : Result.fail(element)

/** Each operation gives the elements that its twin for arrays gives, with the laws of `ArrayLaws.tla.ts`. */
export const agreesWithArray = () => {
  for (const elements of arraysOf([1, 2, 3], 3)) {
    const self = strict(elements)
    const odd = elements.filter(isOdd)
    gives(Iterable_.map(self, (element, index) => element * 10 + index), elements.map((x, i) => x * 10 + i), "map")
    gives(Iterable_.filter(self, isOdd), odd, "filter")
    gives(Iterable_.filterMap(self, keepOdd), Array_.filterMap(elements, keepOdd), "filterMap")
    gives(Iterable_.takeWhile(self, isOdd), Array_.takeWhile(elements, isOdd), "takeWhile")
    gives(Iterable_.filterMapWhile(self, keepOdd), Array_.takeWhileFilter(elements, keepOdd), "filterMapWhile")
    gives(Iterable_.flatMapNullishOr(self, (x) => isOdd(x) ? x : null), odd, "flatMapNullishOr")
    gives(Iterable_.getSomes(Iterable_.map(self, Option.liftPredicate(isOdd))), odd, "getSomes")
    const results = Iterable_.map(self, (x) => isOdd(x) ? Result.succeed(x) : Result.fail(x))
    gives(Iterable_.getSuccesses(results), odd, "getSuccesses")
    gives(Iterable_.getFailures(results), elements.filter((element) => !isOdd(element)), "getFailures")
    const repeated = (element: number) => strict(Array.from({ length: element - 1 }, () => element))
    gives(Iterable_.flatMap(self, repeated), elements.flatMap((element) => Array.from(repeated(element))), "flatMap")
    gives(Iterable_.group(self), Array_.isArrayNonEmpty(elements) ? Array_.group(elements) : [], "group")
    gives(
      Iterable_.groupWith(self, sameParity),
      Array_.isArrayNonEmpty(elements) ? Array_.groupWith(elements, sameParity) : [],
      "groupWith"
    )
    gives(Iterable_.dedupeAdjacent(self), Array_.dedupeAdjacent(elements), "dedupeAdjacent")
    gives(Iterable_.intersperse(self, 0), Array_.intersperse(elements, 0), "intersperse")
    gives(Iterable_.scan(self, 0, (sum, x) => sum * 4 + x), Array_.scan(elements, 0, (sum, x) => sum * 4 + x), "scan")
    gives(Iterable_.prepend(self, 0), [0, ...elements], "prepend")
    gives(Iterable_.append(self, 0), [...elements, 0], "append")
    gives(Iterable_.repeat(self, 2), [...elements, ...elements], "repeat")
    check(
      JSON.stringify(Iterable_.groupBy(self, String)) === JSON.stringify(Array_.groupBy(elements, String)),
      "groupBy"
    )
    check(Iterable_.size(self) === elements.length && Iterable_.isEmpty(self) === (elements.length === 0), "size")
    check(Option.getOrUndefined(Iterable_.head(self)) === elements[0], "head")
    check(Option.getOrUndefined(Iterable_.findFirst(self, isOdd)) === elements.find(isOdd), "findFirst")
    check(Option.getOrUndefined(Iterable_.findLast(self, isOdd)) === elements.findLast(isOdd), "findLast")
    check(Iterable_.some(self, isOdd) === elements.some(isOdd), "some")
    check(Iterable_.countBy(self, isOdd) === odd.length, "countBy")
    check(Iterable_.contains(self, 2) === elements.includes(2), "contains")
    const write = (state: string, element: number, index: number) => `${state}(${element}:${index})`
    check(Iterable_.reduce(self, "", write) === elements.reduce(write, ""), "reduce")
    if (elements.length > 0) {
      const [first, rest] = NonEmptyIterable.unprepend(self as NonEmptyIterable.NonEmptyIterable<number>)
      gives([first, ...{ [Symbol.iterator]: () => rest }], elements, "unprepend")
    }
  }
}

export const cuts = () => {
  for (const elements of [[], [1], [1, 2], [1, 2, 3], [1, 2, 3, 4]]) {
    for (const count of [-1, 0, 0.5, 1, 1.5, 2, 3, 4, 5, Number.POSITIVE_INFINITY, Number.NaN]) {
      const self = strict(elements)
      gives(Iterable_.take(self, count), Array_.take(elements, count), "take")
      gives(Iterable_.drop(self, count), Array_.drop(elements, count), "drop")
      gives(Iterable_.chunksOf(self, count), Array_.chunksOf(elements, count), "chunksOf")
      if (count === Number.POSITIVE_INFINITY) continue
      gives(Iterable_.makeBy((index) => index, { length: count }), Array_.makeBy(count, (index) => index), "makeBy")
      gives(Iterable_.replicate("a", count), Array_.replicate("a", count), "replicate")
    }
  }
}

export const combines = () => {
  const arrays = arraysOf([1, 2], 3)
  for (const left of arrays) {
    for (const right of arrays) {
      const self = strict(left)
      const that = strict(right)
      gives(Iterable_.appendAll(self, that), [...left, ...right], "appendAll")
      gives(Iterable_.prependAll(self, that), [...right, ...left], "prependAll")
      gives(Iterable_.cartesian(self, that), Array_.cartesian(left, right), "cartesian")
      gives(Iterable_.zip(left, right), Array_.zip(left, right), "zip")
    }
  }
}

/** An operation reads no more of an endless iterable than it needs. */
export const stopsReading = () => {
  const numbers = Iterable_.range(1)
  gives(Iterable_.take(Iterable_.filter(numbers, isOdd), 3), [1, 3, 5], "filter")
  gives(Iterable_.take(Iterable_.flatMap(numbers, (n) => Iterable_.replicate(n, n)), 5), [1, 2, 2, 3, 3], "flatMap")
  gives(Iterable_.take(Iterable_.chunksOf(numbers, 2), 2), [[1, 2], [3, 4]], "chunksOf")
  gives(Iterable_.take(Iterable_.groupWith(numbers, (x, y) => x > 3 === y > 3), 1), [[1, 2, 3]], "groupWith")
  gives(Iterable_.take(Iterable_.cartesian(numbers, [1, 2]), 3), [[1, 1], [1, 2], [2, 1]], "cartesian")
  gives(Iterable_.take(Iterable_.cartesian([1, 2], numbers), 2), [[1, 1], [1, 2]], "cartesian")
  gives(Iterable_.take(Iterable_.forever([1, 2]), 5), [1, 2, 1, 2, 1], "forever")
  gives(Iterable_.take(Iterable_.appendAll(numbers, numbers), 2), [1, 2], "appendAll")
  gives(Iterable_.takeWhile(numbers, (element) => element < 3), [1, 2], "takeWhile")
  gives(Iterable_.zip(numbers, ["a", "b"]), [[1, "a"], [2, "b"]], "zip")
  gives(Iterable_.unfold(1, (n) => n > 3 ? Option.none() : Option.some([n, n + 1])), [1, 2, 3], "unfold")
  check(Option.getOrUndefined(Iterable_.findFirst(numbers, (element) => element > 4)) === 5, "findFirst")
}
