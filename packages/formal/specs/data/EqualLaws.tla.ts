// @mutant Equal.ts :: remaining-- => remaining
// @mutant Equal.ts :: return remaining === 0 => return remaining >= 0
// @mutant Equal.ts :: if (selfHash !== undefined && selfHash !== (hashCache.get(that) ?? selfHash)) return false => if (selfHash !== undefined && selfHash === (hashCache.get(that) ?? selfHash)) return false
// @mutant Equal.ts :: if (kind !== objectKind(that)) { => if (false) {
// @mutant Hash.ts :: h ^= f(element) => h = h * 31 + f(element)
// @mutant Hash.ts :: return string("Invalid Date") => return string("Invalid Date" + ((globalThis as any).dates = ((globalThis as any).dates ?? 0) + 1))
// @mutant internal/equal.ts :: backEdges++ => backEdges
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"
import { forgetLastMatch } from "./Caches.ts"

forgetLastMatch()

class Point {
  readonly x: number
  readonly y: number
  constructor(x: number, y: number) {
    this.x = x
    this.y = y
  }
}

/** Equality on the last digit, with a hash that agrees. */
class LastDigit implements Equal.Equal {
  readonly n: number
  constructor(n: number) {
    this.n = n
  }
  [Hash.symbol]() {
    return Hash.number(this.n % 10)
  }
  [Equal.symbol](that: Equal.Equal): boolean {
    return that instanceof LastDigit && this.n % 10 === that.n % 10
  }
}

const key = Symbol("key")

/** Every call makes new values.  The values of one row are equal, and those of two rows aren't. */
const makeRows = (): ReadonlyArray<ReadonlyArray<unknown>> => [
  [null],
  [undefined],
  [true],
  [0, -0],
  [NaN, 0 / 0],
  [1],
  [Infinity],
  ["1"],
  [""],
  [BigInt(1)],
  [key],
  [new Date(0), new Date("1970-01-01T00:00:00Z")],
  [new Date(1)],
  [new Date(NaN), new Date(Infinity)],
  ["Invalid Date"],
  [/a/g, new RegExp("a", "g")],
  [/a/],
  [[], []],
  [{}, {}],
  [new Map()],
  [new Set()],
  [[undefined]],
  [[NaN], [0 / 0]],
  [[0, 1], [-0, 1]],
  [[1, 0]],
  [[[0, 1]]],
  [{ a: 1, b: 2 }, { b: 2, a: 1 }],
  [{ a: 2, b: 1 }],
  [{ a: 1 }],
  [{ a: 1, b: undefined }],
  [{ [key]: 1 }, { [key]: 1 }],
  [new Point(1, 2), new Point(1, 2)],
  [new Point(2, 1)],
  [new LastDigit(3), new LastDigit(13)],
  [new LastDigit(4)],
  [new Map([["a", 1], ["b", 2]]), new Map([["b", 2], ["a", 1]])],
  [new Map([["a", 2], ["b", 1]])],
  [new Map([[{ k: 1 }, [1]], [{ k: 1 }, [2]]]), new Map([[{ k: 1 }, [2]], [{ k: 1 }, [1]]])],
  [new Map([[{ k: 1 }, [1]], [{ k: 1 }, [1]]])],
  [new Set([[1], [2]]), new Set([[2], [1]])],
  [new Set([[1], [1]])],
  [new Set([1, 2]), new Set([2, 1])],
  [new Set(["1", 2])],
  [Uint8Array.of(1, 2), Uint8Array.of(1, 2)],
  [Uint8Array.of(2, 1)],
  [Option.some([1]), Option.some([1])],
  [Option.some(1)],
  [Option.none(), Option.none()]
]

const rows = makeRows()
const copies = makeRows()

const isLawful = (row: number) => {
  for (const self of rows[row]) {
    check(Equal.equals(self, self), `reflexive: row ${row}`)
    check(Hash.hash(self) === Hash.hash(self), `one hash: row ${row}`)
    for (let other = 0; other < rows.length; other++) {
      for (const that of copies[other]) {
        const isSame = row === other
        check(Equal.equals(self, that) === isSame, `row ${row} and row ${other}`)
        check(Equal.equals(that, self) === isSame, `symmetric: row ${row} and row ${other}`)
        check(Equal.equals(that)(self) === isSame, `the other call: row ${row} and row ${other}`)
        check(!isSame || Hash.hash(self) === Hash.hash(that), `equal values have one hash: row ${row}`)
        // As the element of an array, a map and a set, with both hashes known by now
        check(Equal.equals([1, self], [1, that]) === isSame, `in an array: row ${row} and row ${other}`)
        check(Equal.equals(new Set([self]), new Set([that])) === isSame, `in a set: row ${row} and row ${other}`)
        check(Equal.equals(new Map([[self, 1]]), new Map([[that, 1]])) === isSame, `a key: row ${row} and row ${other}`)
      }
    }
  }
}

const lists: ReadonlyArray<ReadonlyArray<number>> = [
  [],
  [1],
  [1, 1],
  [2, 1],
  [1, 2],
  [1, 2, 2],
  [2, 1, 1],
  [2, 1, 2],
  [3, 1, 2],
  [11, 1, 2]
]
const count = (list: ReadonlyArray<number>, item: number) => list.filter((other) => other === item).length

/** compareHashed pairs the items off (Matching.tla), here for sets of objects and for equality on the last digit. */
const pairsOff = (row: number) => {
  for (const that of lists) {
    const self = lists[row]
    const isSame = self.length === that.length && self.every((n) => count(self, n) === count(that, n))
    const boxed = (list: ReadonlyArray<number>) => new Set(list.map((n) => ({ n })))
    check(Equal.equals(boxed(self), boxed(that)) === isSame, `sets of ${self} and ${that}`)
    const pairs = (list: ReadonlyArray<number>) => new Map(list.map((n) => [{ n }, { n }]))
    check(Equal.equals(pairs(self), pairs(that)) === isSame, `maps of ${self} and ${that}`)

    const digits = (list: ReadonlyArray<number>) => list.map((n) => n % 10)
    const isSameDigit = self.length === that.length &&
      digits(self).every((n) => count(digits(self), n) === count(digits(that), n))
    const compareSets = Equal.makeCompareSet<number>((a, b) => a % 10 === b % 10)
    check(compareSets(self, that) === isSameDigit, `last digits of ${self} and ${that}`)
    const compareMaps = Equal.makeCompareMap<number, number>((a, b) => a === b, (a, b) => a % 10 === b % 10)
    const entries = (list: ReadonlyArray<number>) => list.map((n): readonly [number, number] => [0, n])
    check(
      compareMaps(entries(self), entries(that)) === isSameDigit,
      `values with the last digits of ${self} and ${that}`
    )
  }
}

interface Node {
  readonly value: number
  next: Node | undefined
}
const makeCycle = (values: ReadonlyArray<number>): Node => {
  const nodes = values.map((value): Node => ({ value, next: undefined }))
  nodes.forEach((node, i) => node.next = nodes[(i + 1) % nodes.length])
  return nodes[0]
}

const comparesCycles = () => {
  check(Equal.equals(makeCycle([1]), makeCycle([1])), "one node")
  check(Equal.equals(makeCycle([1, 2]), makeCycle([1, 2])), "two nodes")
  check(!Equal.equals(makeCycle([1, 2]), makeCycle([1, 3])), "another value")
  check(!Equal.equals(makeCycle([1, 2]), makeCycle([2, 1])), "another start")
  check(!Equal.equals(makeCycle([1]), { value: 1, next: undefined }), "no cycle")
  const self = makeCycle([1, 2])
  const that = makeCycle([1, 2])
  check(Hash.hash(self) === Hash.hash(that) && Equal.equals(self.next, that.next), "from the next node")
  check(Hash.hash(self.next) === Hash.hash(makeCycle([1, 2]).next), "the hash of a node doesn't depend on earlier ones")
}

// Their hashes are random, which tla-ts doesn't model.
const comparesReferences = () => {
  const f = () => 1
  check(Equal.equals(f, f) && !Equal.equals(f, () => 1), "a function is equal to itself")
  const self = Equal.byReferenceUnsafe({ a: 1 })
  const that = { a: 1 }
  check(Equal.equals(self, self), "a reference is equal to itself")
  check(!Equal.equals(self, that) && !Equal.equals(that, self), "and to nothing else")
  const proxy = Equal.byReference(that)
  check(
    proxy.a === 1 && !Equal.equals(proxy, that) && Equal.equals(proxy, proxy),
    "byReference leaves the object as it is"
  )
  check(Equal.equals(that, { a: 1 }), "the object is still compared by its fields")
}

const hashes = () => {
  check(!Equal.equals(new Map(), new Set()) && !Equal.equals([], {}), "values of two kinds, with no hash known yet")
  for (const n of [0, 1, -1, 0.5, 2 ** 31, 2 ** 53, 1e300, -1e-300, NaN, Infinity, -Infinity]) {
    const hash = Hash.number(n)
    check(hash === (hash | 0) && hash === Hash.hash(n), `the hash of ${n} is a 32-bit integer`)
    check(hash === Hash.optimize(hash), "optimize has nothing more to do")
  }
  const keys = { a: 1, b: 2, c: 3 }
  check(Hash.structureKeys(keys, ["a", "b"]) === Hash.structureKeys(keys, ["b", "a"]), "the order of the keys is free")
  check(Hash.structureKeys(keys, ["a", "b"]) !== Hash.structureKeys(keys, ["a", "c"]), "the other keys count")
  check(Hash.array([1, 2]) === Hash.hash([1, 2]) && Hash.array([1, 2]) !== Hash.array([2, 1]), "array")
  check(Hash.structure({ a: 1 }) === Hash.hash({ a: 1 }), "structure")
}

const cases: ReadonlyArray<() => void> = [
  hashes,
  comparesCycles,
  comparesReferences,
  ...lists.map((_, row) => () => pairsOff(row)),
  ...rows.map((_, row) => () => isLawful(row))
]

let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
