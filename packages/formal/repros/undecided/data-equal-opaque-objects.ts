// `Equal.equals` compares two objects of the same class by their own properties. An object that keeps its state in
// internal slots or private fields has none, so all of them are equal: the docs say that objects are compared by their
// enumerable keys, but not what happens to such classes. (Dates, maps, sets and URLs have their own cases.)
import * as Equal from "effect/Equal"

class Counter {
  readonly #count: number
  constructor(count: number) {
    this.#count = count
  }
  read() {
    return this.#count
  }
}

const actual = {
  "boxed numbers": Equal.equals(Object(1), Object(2)),
  promises: Equal.equals(Promise.resolve(1), Promise.resolve(2)),
  "private fields": Equal.equals(new Counter(1), new Counter(2))
}
console.log("different values are equal:", actual)
process.exitCode = Object.values(actual).some((isEqual) => isEqual) ? 1 : 0
