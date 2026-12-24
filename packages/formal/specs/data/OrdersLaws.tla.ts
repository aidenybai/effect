// @mutant Order.ts :: if (globalThis.Number.isNaN(that)) return 1 // any number > NaN => if (globalThis.Number.isNaN(that)) return -1
// @mutant Order.ts :: return Number(aLen, bLen) => return 0
// @mutant Order.ts :: O(self, that) > -1 ? self : that => O(self, that) > -1 ? that : self
// @mutant Ordering.ts :: self !== 0 ? self : that => that !== 0 ? that : self
// @mutant Equivalence.ts :: if (selfKeys.length !== thatKeys.length) return false => if (selfKeys.length > thatKeys.length) return false
import * as Combiner from "effect/Combiner"
import * as Equivalence from "effect/Equivalence"
import * as Order from "effect/Order"
import * as Ordering from "effect/Ordering"
import * as Reducer from "effect/Reducer"
import { check } from "../../src/World.ts"

const numbers = [NaN, -Infinity, -Number.MAX_SAFE_INTEGER, -1, -0, 0, Number.MIN_VALUE, 1, 2 ** 53, Infinity]
type NumberIndex = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
const strings = ["", "\0", "10", "9", "A", "a", "aa", "\ud800", "\u{1d4b3}", "\uffff"]

const isOrder = <A>(O: Order.Order<A>, x: A, y: A, z: A, name: string) => {
  check(O(x, x) === 0, `${name} is reflexive`)
  check(O(x, y) === Ordering.reverse(O(y, x)), `${name} is antisymmetric`)
  check(O(x, y) > 0 || O(y, z) > 0 || O(x, z) <= 0, `${name} is transitive`)
}

const isEquivalence = <A>(E: Equivalence.Equivalence<A>, x: A, y: A, z: A, name: string) => {
  check(E(x, x), `${name} is reflexive`)
  check(E(x, y) === E(y, x), `${name} is symmetric`)
  check(!E(x, y) || !E(y, z) || E(x, z), `${name} is transitive`)
}

export const ordersPrimitives = (i: NumberIndex, j: NumberIndex, k: NumberIndex) => {
  const [x, y, z] = [numbers[i], numbers[j], numbers[k]]
  isOrder(Order.Number, x, y, z, "Number")
  isOrder(Order.String, strings[i], strings[j], strings[k], "String")
  isOrder(Order.Date, new Date(x), new Date(y), new Date(z), "Date")
  isEquivalence(Equivalence.Number, x, y, z, "Number")
  isEquivalence(Equivalence.String, strings[i], strings[j], strings[k], "String")
  isEquivalence(Equivalence.Date, new Date(x), new Date(y), new Date(z), "Date")
  check((Order.Number(x, y) === 0) === Equivalence.Number(x, y), "the order and the equivalence agree")
  check(Order.isLessThan(Order.Number)(x, y) === (x < y || (Number.isNaN(x) && !Number.isNaN(y))), "NaN comes first")
}

/** min and max are a lattice, and clamp keeps a value between its bounds. */
export const boundsNumbers = (i: NumberIndex, j: NumberIndex, k: NumberIndex) => {
  const [x, y, z] = [numbers[i], numbers[j], numbers[k]]
  const min = Order.min(Order.Number)
  const max = Order.max(Order.Number)
  check(Object.is(min(min(x, y), z), min(x, min(y, z))), "min is associative")
  check(Object.is(max(max(x, y), z), max(x, max(y, z))), "max is associative")
  check(Object.is(min(x, max(x, y)), x) && Object.is(max(x, min(x, y)), x), "min and max absorb each other")
  const equal = Equivalence.Number
  check(equal(Combiner.min(Order.Number).combine(x, y), min(x, y)), "Combiner.min is Order.min up to the order")
  check(equal(Combiner.max(Order.Number).combine(x, y), max(x, y)), "Combiner.max is Order.max up to the order")
  if (Order.isGreaterThan(Order.Number)(y, z)) return
  const bounds = { minimum: y, maximum: z }
  const clamped = Order.clamp(Order.Number)(x, bounds)
  check(Order.isBetween(Order.Number)(clamped, bounds), "clamp ends between the bounds")
  check(!Order.isBetween(Order.Number)(x, bounds) || Object.is(clamped, x), "clamp keeps a value between them")
}

const lists: ReadonlyArray<ReadonlyArray<number>> = [[], [NaN], [0], [-0], [1], [0, NaN], [0, 1], [-0, 1], [1, 0], [
  0,
  1,
  2
]]

export const ordersLists = (i: NumberIndex, j: NumberIndex, k: NumberIndex) => {
  const [x, y, z] = [lists[i], lists[j], lists[k]]
  isOrder(Order.Array(Order.Number), x, y, z, "Array")
  isEquivalence(Equivalence.Array(Equivalence.Number), x, y, z, "Array")
  check(
    (Order.Array(Order.Number)(x, y) === 0) === Equivalence.Array(Equivalence.Number)(x, y),
    "the order and the equivalence of arrays agree"
  )
  if (x.length < y.length && x.every((value, index) => Equivalence.Number(value, y[index]))) {
    check(Order.Array(Order.Number)(x, y) === -1, "a prefix comes first")
  }
}

const records: ReadonlyArray<Record<string, number>> = [{}, { a: 1 }, { a: NaN }, { b: 1 }, { a: 1, b: 1 }, {
  b: 1,
  a: 1
}]

export const comparesRecords = (i: 0 | 1 | 2 | 3 | 4 | 5, j: 0 | 1 | 2 | 3 | 4 | 5, k: 0 | 1 | 2 | 3 | 4 | 5) => {
  const [x, y, z] = [records[i], records[j], records[k]]
  isEquivalence(Equivalence.Record(Equivalence.Number), x, y, z, "Record")
}

/** Structs and tuples compare like the combined orders of their fields. */
export const combinesFields = (a: NumberIndex, b: 0 | 4 | 5 | 7, c: NumberIndex, d: 0 | 4 | 5 | 7) => {
  const x = { a: numbers[a], b: numbers[b] }
  const y = { a: numbers[c], b: numbers[d] }
  const first = Order.mapInput(Order.Number, (self: typeof x) => self.a)
  const second = Order.mapInput(Order.Number, (self: typeof x) => self.b)
  const expected = Order.combine(first, second)(x, y)
  check(Order.combineAll([first, second])(x, y) === expected, "combineAll folds combine")
  check(Order.makeReducer<typeof x>().combineAll([first, second])(x, y) === expected, "and so does the reducer")
  check(Order.Struct({ a: Order.Number, b: Order.Number })(x, y) === expected, "Struct combines its fields")
  check(Order.Tuple([Order.Number, Order.Number])([x.a, x.b], [y.a, y.b]) === expected, "Tuple combines its elements")
  const isEqual = Equivalence.Struct({ a: Equivalence.Number, b: Equivalence.Number })
  check(isEqual(x, y) === (expected === 0), "Struct has the matching equivalence")
}

type Sign = -1 | 0 | 1

export const reducesOrderings = (a: Sign, b: Sign, c: Sign) => {
  const { combine, combineAll, initialValue } = Ordering.Reducer
  check(combine(combine(a, b), c) === combine(a, combine(b, c)), "the reducer is associative")
  check(combine(initialValue, a) === a && combine(a, initialValue) === a, "0 is its identity")
  check(combineAll([a, b, c]) === combine(combine(a, b), c), "combineAll folds combine")
  check(combineAll([]) === initialValue, "nothing reduces to the initial value")
  check(Ordering.reverse(combine(a, b)) === combine(Ordering.reverse(a), Ordering.reverse(b)), "reverse distributes")
}

const words = ["", "a", "b", "ab"]

export const combinesWords = (i: 0 | 1 | 2 | 3, j: 0 | 1 | 2 | 3, k: 0 | 1 | 2 | 3) => {
  const [x, y, z] = [words[i], words[j], words[k]]
  const concat = Reducer.make<string>((self, that) => self + that, "")
  check(concat.combineAll([x, y, z]) === concat.combine(concat.combineAll([x]), concat.combineAll([y, z])), "it splits")
  const flipped = Reducer.flip(concat)
  check(flipped.combineAll([x, y, z]) === z + y + x, "flip reverses the fold")
  check(Combiner.flip(Combiner.flip(concat)).combine(x, y) === x + y, "flip undoes itself")
  const joined = Combiner.intercalate(",")(concat)
  check(
    joined.combine(joined.combine(x, y), z) === joined.combine(x, joined.combine(y, z)),
    "intercalate is associative"
  )
  const [first, last, constant] = [Combiner.first<string>(), Combiner.last<string>(), Combiner.constant("c")]
  check(first.combine(x, y) === x && last.combine(x, y) === y && constant.combine(x, y) === "c", "they pick one value")
}
