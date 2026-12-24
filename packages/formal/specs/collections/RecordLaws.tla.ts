// @mutant Record.ts :: if (!has(out, key)) { => if (has(out, key)) {
// @mutant Record.ts :: is(self, that) && is(that, self) => is(self, that)
// @mutant internal/record.ts :: if (key === "__proto__") { => if (key === "__proto") {
import * as Equal from "effect/Equal"
import * as Option from "effect/Option"
import * as Record_ from "effect/Record"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

type Key = "a" | "b" | "__proto__" | "constructor"
type Model = ReadonlyMap<string, number>

/** `__proto__` and `constructor` are keys like any other: only what a record itself has counts. */
const names: ReadonlyArray<Key> = ["a", "b", "__proto__", "constructor"]

const make = (model: Model): Record<string, number> => {
  const record: Record<string, number> = {}
  for (const [key, value] of model) {
    Object.defineProperty(record, key, { value, configurable: true, enumerable: true, writable: true })
  }
  return record
}

const models = (values: ReadonlyArray<number>): Array<Model> => {
  let found: Array<Model> = [new Map()]
  for (const name of names) {
    found = found.flatMap((model) => [model, ...values.map((value) => new Map([...model, [name, value]]))])
  }
  return found
}

const is = (actual: Record<string, unknown>, expected: ReadonlyMap<string, unknown>, operation: string) => {
  const keys = Object.keys(actual)
  check(keys.length === expected.size && keys.every((key) => actual[key] === expected.get(key)), operation)
  check(Object.getPrototypeOf(actual) === Object.prototype, `${operation} keeps the prototype`)
}

const select = (model: Model, keep: (value: number, key: string) => boolean) =>
  new Map(Array.from(model).filter(([key, value]) => keep(value, key)))

const isOdd = (value: number) => value % 2 === 1

export const agreesWithMap = () => {
  for (const model of models([1, 2])) {
    const self = make(model)
    is(Record_.map(self, (value, key) => key + value), new Map(Array.from(model, ([k, v]) => [k, k + v])), "map")
    is(Record_.filter(self, isOdd), select(model, isOdd), "filter")
    const [passes, fails] = Record_.partition(
      self,
      (value) => isOdd(value) ? Result.succeed(value) : Result.fail(value)
    )
    is(passes, select(model, isOdd), "partition passes")
    is(fails, select(model, (value) => !isOdd(value)), "partition fails")
    is(Record_.fromEntries(Record_.toEntries(self)), model, "fromEntries undoes toEntries")
    is(Record_.fromIterableWith(model, (entry) => entry), model, "fromIterableWith")
    is(Record_.getSomes(Record_.map(self, Option.liftPredicate(isOdd))), select(model, isOdd), "getSomes")
    is(
      Record_.mapKeys(self, (key) => key === "a" ? "__proto__" : key === "__proto__" ? "a" : key),
      new Map(
        Array.from(model, ([key, value]) => [key === "a" ? "__proto__" : key === "__proto__" ? "a" : key, value])
      ),
      "mapKeys"
    )
    check(Record_.size(self) === model.size && Record_.isEmptyRecord(self) === (model.size === 0), "size")
    check(
      Record_.reduce(self, 0, (sum, value) => sum + value) === [...model.values()].reduce((x, y) => x + y, 0),
      "reduce"
    )
    check(Record_.some(self, isOdd) === [...model.values()].some(isOdd), "some")
    check(Record_.every(self, isOdd) === [...model.values()].every(isOdd), "every")
    for (const key of names) {
      check(Record_.has(self, key) === model.has(key), "has")
      check(Option.getOrUndefined(Record_.get(self, key)) === model.get(key), "get")
      is(Record_.set(self, key, 3), new Map([...model, [key, 3]]), "set")
      is(Record_.remove(self, key), select(model, (_, other) => other !== key), "remove")
      const modified = Record_.modify(self, key, (value) => value + 2)
      check(Option.isSome(modified) === model.has(key), "modify")
      if (Option.isSome(modified)) is(modified.value, new Map([...model, [key, model.get(key)! + 2]]), "modify")
      const popped = Record_.pop(self, key)
      check(Option.isSome(popped) === model.has(key), "pop")
      if (Option.isSome(popped)) is(popped.value[1], select(model, (_, other) => other !== key), "pop")
    }
    is(self, model, "the record itself stays")
  }
}

export const combines = () => {
  const all = models([1])
  const subtract = (self: number, that: number) => self - that
  for (const left of all) {
    for (const second of all) {
      const right = new Map(Array.from(second, ([key]) => [key, key === "a" ? 1 : 5]))
      const self = make(left)
      const that = make(right)
      const both = new Map(Array.from(select(left, (_, key) => right.has(key)), ([k, v]) => [k, v - right.get(k)!]))
      const onlyLeft = select(left, (_, key) => !right.has(key))
      const onlyRight = select(right, (_, key) => !left.has(key))
      is(Record_.union(self, that, subtract), new Map([...onlyLeft, ...onlyRight, ...both]), "union")
      is(Record_.intersection(self, that, subtract), both, "intersection")
      is(Record_.difference(self, that), new Map([...onlyLeft, ...onlyRight]), "difference")
      const isBelow = Array.from(left).every(([key, value]) => right.get(key) === value)
      check(Record_.isSubrecord(self, that) === isBelow, "isSubrecord")
      const areEqual = isBelow && left.size === right.size
      check(Record_.makeEquivalence(Equal.asEquivalence<number>())(self, that) === areEqual, "makeEquivalence")
    }
  }
}
