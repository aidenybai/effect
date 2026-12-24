// @mutant Struct.ts :: Object.hasOwn(mapping, k) ? mapping[k]! : k => k
// @mutant Struct.ts :: typeof candidate === "number" && String(candidate) === key => false
// @mutant Struct.ts :: if (options?.omitKeyWhen?.(iv)) continue => if (options?.omitKeyWhen) continue
// @mutant Tuple.ts :: !toDrop.has(i) => toDrop.has(i)
// @mutant Tuple.ts :: mapping[i] !== undefined ? self[mapping[i]] : e => mapping[i] !== undefined ? self[i] : e
// @mutant Data.ts :: ({ ...props, _tag: tag }) => ({ _tag: tag, ...props })
// @mutant internal/record.ts :: if (key === "__proto__") { => if (key === "") {
// @mutant Utils.ts :: this.done = true => this.done = false
import * as Boolean from "effect/Boolean"
import * as Cause from "effect/Cause"
import * as Data from "effect/Data"
import * as Effect from "effect/Effect"
import * as Equal from "effect/Equal"
import * as Exit from "effect/Exit"
import * as Hash from "effect/Hash"
import * as Number from "effect/Number"
import * as Option from "effect/Option"
import * as PrimaryKey from "effect/PrimaryKey"
import * as String from "effect/String"
import * as Struct from "effect/Struct"
import * as Tuple from "effect/Tuple"
import * as UndefinedOr from "effect/UndefinedOr"
import * as Utils from "effect/Utils"
import { check } from "../../src/World.ts"

const same = (self: unknown, that: unknown, message: string) => check(Equal.equals(self, that), message)

// ---------------------------------------------------------------------------------------------------------------------
// Struct
// ---------------------------------------------------------------------------------------------------------------------

const symbol: unique symbol = Symbol.for("formal/data/key")

interface Fields {
  readonly a?: number
  readonly b?: number
  readonly 0?: number
  readonly [symbol]?: number
}
type Key = keyof Fields

const structs: ReadonlyArray<Fields> = [
  {},
  { a: 1 },
  { b: 2, a: 1 },
  { a: 0, 0: 5 },
  { [symbol]: 3, b: 4 },
  { a: 1, b: 2, 0: 3, [symbol]: 4 }
]
const keySets: ReadonlyArray<ReadonlyArray<Key>> = [[], ["a"], [0], [symbol], ["b", "a"], ["a", "b", 0, symbol]]

interface Increment extends Struct.Lambda {
  readonly "~lambda.out": number
}
const increment = Struct.lambda<Increment & ((n: number) => number)>((n) => n + 1)
interface Double extends Struct.Lambda {
  readonly "~lambda.out": number
}
const double = Struct.lambda<Double & ((n: number) => number)>((n) => n * 2)
interface Identity extends Struct.Lambda {
  readonly "~lambda.out": number
}
const identity = Struct.lambda<Identity & ((n: number) => number)>((n) => n)
interface Both extends Struct.Lambda {
  readonly "~lambda.out": number
}
const both = Struct.lambda<Both & ((n: number) => number)>((n) => (n + 1) * 2)

const picks = (self: Fields) => {
  for (const keys of keySets) {
    const picked = Struct.pick(self, keys)
    const omitted = Struct.omit(self, keys)
    same(Struct.assign(omitted, picked), self, "pick and omit are the two parts")
    same(Struct.assign(picked, omitted), self, "in both orders")
    for (const key of ["a", "b", 0, symbol] as const) {
      const isIn = Object.hasOwn(self, key)
      const isPicked = keys.includes(key)
      check(Object.hasOwn(picked, key) === (isIn && isPicked), "pick has the keys")
      check(Object.hasOwn(omitted, key) === (isIn && !isPicked), "omit has the others")
      if (isIn) check((isPicked ? picked : omitted)[key as never] === self[key], "with their values")
    }
    same(
      Struct.assign(Struct.mapPick(self, keys, increment), {}),
      Struct.assign(omitted, Struct.map(picked, increment)),
      "mapPick"
    )
    same(Struct.mapOmit(self, keys, increment), Struct.assign(picked, Struct.map(omitted, increment)), "mapOmit")
    for (const others of keySets) {
      same(
        Struct.pick(picked as Fields, others),
        Struct.pick(self, keys.filter((k) => others.includes(k))),
        "pick twice"
      )
      same(Struct.omit(omitted as Fields, others), Struct.omit(self, [...keys, ...others]), "omit twice")
    }
  }
  same(Struct.map(self, identity), self, "map of the identity")
  same(Struct.map(Struct.map(self, increment), double), Struct.map(self, both), "map of a composition")
  same(Struct.keys(self), Object.keys(self), "keys")
  check(Struct.get(self, "a") === self.a, "get")
}

const assigns = (self: Fields, that: Fields) => {
  const assigned: Fields = Struct.assign(self, that)
  for (const key of ["a", "b", 0, symbol] as const) {
    check(assigned[key] === (Object.hasOwn(that, key) ? that[key] : self[key]), "assign takes the later value")
  }
  for (const third of structs) {
    same(Struct.assign(assigned, third), Struct.assign(self, Struct.assign(that, third)), "assign is associative")
  }
  same(Struct.assign(self, {}), self, "assign has an identity")
  const eq = Struct.makeEquivalence({ a: (x: unknown, y: unknown) => x === y })
  check(eq({ a: self.a }, { a: that.a }) === (self.a === that.a), "makeEquivalence")
}

const evolves = () => {
  const self = { a: 1, b: "x", c: true }
  same(Struct.evolve(self, { a: (n) => n + 1, b: (s) => s.length }), { a: 2, b: 1, c: true }, "evolve")
  same(Struct.evolveKeys(self, { a: (k) => `${k}!` }), { "a!": 1, b: "x", c: true }, "evolveKeys")
  same(Struct.evolveEntries(self, { a: (k, v) => [`${k}${v}`, v + 1] }), { a1: 2, b: "x", c: true }, "evolveEntries")
  const renamed = Struct.renameKeys(self, { a: "b", b: "a" })
  same(renamed, { b: 1, a: "x", c: true }, "renameKeys swaps")
  same(Struct.renameKeys(renamed, { a: "b", b: "a" }), self, "and swaps back")
  same(Struct.renameKeys(self, {}), self, "no new names")
  same(Struct.Record(["a", "b"], 1), { a: 1, b: 1 }, "Record")

  // A key that JavaScript treats in its own way is a key like the others
  const parsed: Record<string, unknown> = JSON.parse("{\"__proto__\":1,\"a\":2}")
  for (
    const copy of [
      Struct.pick(parsed, ["__proto__", "a"]),
      Struct.omit(parsed, []),
      Struct.assign({}, parsed),
      Struct.renameKeys({ b: 1, a: 2 }, { b: "__proto__" })
    ]
  ) {
    check(Object.getPrototypeOf(copy) === Object.prototype, "the prototype stays")
    check(Object.hasOwn(copy, "__proto__") && Object.keys(copy).length === 2, "the key is there")
  }
  check(Object.keys(Struct.Record(["__proto__"], 1)).length === 1, "Record too")
}

interface Totals {
  readonly n: number
  readonly s: string
  readonly b: boolean
}
const totals: ReadonlyArray<Totals> = [
  { n: 0, s: "", b: false },
  { n: 1, s: "a", b: true },
  { n: -2, s: "bc", b: false }
]

const combines = () => {
  const reducer = Struct.makeReducer<Totals>({
    n: Number.ReducerSum,
    s: String.ReducerConcat,
    b: Boolean.ReducerOr
  })
  const tuples = Tuple.makeReducer<readonly [number, string]>([Number.ReducerSum, String.ReducerConcat])
  for (const x of totals) {
    same(reducer.combine(x, reducer.initialValue), x, "the right identity of a struct")
    same(reducer.combine(reducer.initialValue, x), x, "the left identity of a struct")
    same(tuples.combine([x.n, x.s], tuples.initialValue), [x.n, x.s], "the right identity of a tuple")
    same(tuples.combine(tuples.initialValue, [x.n, x.s]), [x.n, x.s], "the left identity of a tuple")
    for (const y of totals) {
      for (const z of totals) {
        same(reducer.combine(reducer.combine(x, y), z), reducer.combine(x, reducer.combine(y, z)), "structs associate")
        same(
          tuples.combine(tuples.combine([x.n, x.s], [y.n, y.s]), [z.n, z.s]),
          tuples.combine([x.n, x.s], tuples.combine([y.n, y.s], [z.n, z.s])),
          "tuples associate"
        )
        const all = reducer.combineAll([x, y, z])
        same(all, { n: x.n + y.n + z.n, s: x.s + y.s + z.s, b: x.b || y.b || z.b }, "combineAll")
      }
    }
  }

  // Leaving out what is missing, for values that can be missing
  const optional = Struct.makeReducer<{ readonly n: number | undefined; readonly s: string }>({
    n: UndefinedOr.makeReducer(Number.ReducerSum),
    s: String.ReducerConcat
  }, { omitKeyWhen: (value) => value === undefined })
  same(optional.initialValue, { s: "" }, "a missing value is left out")
  same(optional.combine(optional.initialValue, { n: 1, s: "a" }), { n: 1, s: "a" }, "and is the identity")
  same(optional.combine({ n: undefined, s: "a" }, { n: undefined, s: "b" }), { s: "ab" }, "also from both")
}

// ---------------------------------------------------------------------------------------------------------------------
// Tuple
// ---------------------------------------------------------------------------------------------------------------------

const splitsTuples = () => {
  const self = Tuple.make(1, 2, 3)
  const indices: ReadonlyArray<ReadonlyArray<0 | 1 | 2>> = [[], [0], [2], [2, 0], [0, 1, 2], [1, 1]]
  for (const chosen of indices) {
    same(Tuple.pick(self, chosen), chosen.map((i) => self[i]), "pick has the elements in this order")
    same(Tuple.omit(self, chosen), self.filter((_, i) => !chosen.some((j) => i === j)), "omit has the others")
    same(
      Tuple.mapPick(self, chosen, increment),
      self.map((n, i) => chosen.some((j) => i === j) ? n + 1 : n),
      "mapPick of a tuple"
    )
    same(
      Tuple.mapOmit(self, chosen, increment),
      self.map((n, i) => chosen.some((j) => i === j) ? n : n + 1),
      "mapOmit of a tuple"
    )
  }
  same(Tuple.appendElement(self, 4), [1, 2, 3, 4], "appendElement")
  same(Tuple.appendElements(self, [4, 5]), Tuple.appendElement(Tuple.appendElement(self, 4), 5), "appendElements")
  same(Tuple.appendElements([], self), self, "nothing before")
  same(Tuple.appendElements(self, []), self, "nothing after")
  same(Tuple.evolve(self, [(n) => n + 1, undefined, (n) => `${n}`]), [2, 2, "3"], "evolve of a tuple")
  const swapped = Tuple.renameIndices(self, ["2", "1", "0"])
  same(swapped, [3, 2, 1], "renameIndices")
  same(Tuple.renameIndices(swapped, ["2", "1", "0"]), self, "and back")
  same(Tuple.map(Tuple.map(self, increment), double), Tuple.map(self, both), "map of a tuple")
  same(Tuple.map(self, identity), self, "map of the identity of a tuple")
  check(Tuple.get(self, 1) === 2, "get of a tuple")
  check(Tuple.isTupleOf(self, 3) && !Tuple.isTupleOf(self, 2), "isTupleOf")
  check(Tuple.isTupleOfAtLeast(self, 2) && !Tuple.isTupleOfAtLeast(self, 4), "isTupleOfAtLeast")
}

// ---------------------------------------------------------------------------------------------------------------------
// Data, PrimaryKey, Utils
// ---------------------------------------------------------------------------------------------------------------------

class Person extends Data.Class<{ readonly name: string; readonly age?: number }> {}
class Animal extends Data.Class<{ readonly name: string }> {}
class Cat extends Data.TaggedClass("Cat")<{ readonly name: string }> {}
class NotFound extends Data.TaggedError("NotFound")<{ readonly id: number }> {}
class Failed extends Data.Error<{ readonly message: string }> {}
class Bare extends Data.TaggedClass("Bare")<{}> {}

type Shape = Data.TaggedEnum<{
  Circle: { readonly radius: number }
  Square: { readonly side: number }
  Empty: {}
}>
const Shape = Data.taggedEnum<Shape>()

const isData = () => {
  const mike = new Person({ name: "Mike" })
  same(mike, new Person({ name: "Mike" }), "the same fields")
  check(Hash.hash(mike) === Hash.hash(new Person({ name: "Mike" })), "and the same hash")
  check(!Equal.equals(mike, new Person({ name: "John" })), "another name")
  check(!Equal.equals(mike, new Person({ name: "Mike", age: 1 })), "another field")
  check(Equal.equals(mike, new Animal({ name: "Mike" })), "the class makes no difference, only the shape")
  check(mike.pipe((person) => person.name) === "Mike", "pipe")
  const cat = new Cat({ name: "Tom" })
  check(cat._tag === "Cat" && cat.name === "Tom" && Object.hasOwn(cat, "_tag"), "TaggedClass")
  same(cat, new Cat({ name: "Tom" }), "tagged classes are equal")
  same(new Bare(), new Bare(), "without fields")

  const error = new NotFound({ id: 1 })
  check(
    error instanceof Error && error._tag === "NotFound" && error.name === "NotFound" && error.id === 1,
    "TaggedError"
  )
  check(new Failed({ message: "no" }).message === "no", "Error has its message")
  const exit = Effect.runSyncExit(Effect.gen(function*() {
    return yield* error
  }))
  check(Exit.isFailure(exit) && Cause.squash(exit.cause) === error, "an error is an effect that fails with it")
}

const isEnum = () => {
  const shapes = [Shape.Circle({ radius: 1 }), Shape.Square({ side: 2 }), Shape.Empty()]
  same(shapes, [{ _tag: "Circle", radius: 1 }, { _tag: "Square", side: 2 }, { _tag: "Empty" }], "plain objects")
  const cases = {
    Circle: (circle: { readonly radius: number }) => circle.radius,
    Square: (square: { readonly side: number }) => square.side,
    Empty: () => 0
  }
  for (const shape of shapes) {
    const tags = (["Circle", "Square", "Empty"] as const).filter((tag) => Shape.$is(tag)(shape))
    same(tags, [shape._tag], "$is finds the one tag")
    check(Shape.$match(shape, cases) === Shape.$match(cases)(shape), "both ways to call $match")
  }
  same(shapes.map(Shape.$match(cases)), [1, 2, 0], "$match calls the case of the tag")
  check(!Shape.$is("Circle")(null) && !Shape.$is("Circle")("Circle"), "$is of others")
  // The tag wins over a field with its name
  const untyped: { readonly Circle: (props: unknown) => { readonly _tag: string } } = Shape as never
  check(untyped.Circle({ _tag: "Square" })._tag === "Circle", "the tag stays")
}

const isKeyed = () => {
  class User implements PrimaryKey.PrimaryKey {
    readonly id: number
    constructor(id: number) {
      this.id = id
    }
    [PrimaryKey.symbol]() {
      return `user-${this.id}`
    }
  }
  const user = new User(1)
  check(PrimaryKey.isPrimaryKey(user) && PrimaryKey.value(user) === "user-1", "value")
  check(!PrimaryKey.isPrimaryKey({ id: 1 }) && !PrimaryKey.isPrimaryKey(null), "isPrimaryKey")

  // One yield, which gives back what `next` gets
  const once = new Utils.SingleShotGen<string, number>("a")
  same([once.next(5).value, once.next(6).value, once.done], ["a", 6, true], "SingleShotGen")
  const gen = function*() {
    const n: number = yield* { [Symbol.iterator]: () => new Utils.SingleShotGen<string, number>("ask") }
    return n + 1
  }
  const iterator = gen()
  same(iterator.next(), { value: "ask", done: false }, "yields the value")
  same(iterator.next(1 as never), { value: 2, done: true }, "and returns the answer")
  check(Utils.internalCall(() => 5) === 5, "internalCall")
  same(Option.some(Tuple.make(1)), Option.some([1]), "a tuple is an array")
}

const cases: ReadonlyArray<() => void> = [
  ...structs.map((self) => () => picks(self)),
  ...structs.flatMap((self) => structs.map((that) => () => assigns(self, that))),
  evolves,
  combines,
  splitsTuples,
  isData,
  isEnum,
  isKeyed
]

let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
