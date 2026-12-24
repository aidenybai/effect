// @mutant TxHashSet.ts :: TxRef.set(self.ref, HashSet.remove(currentSet, value)) => TxRef.set(self.ref, HashSet.empty())
// @mutant TxHashSet.ts :: const diff = HashSet.difference(set1, set2) => const diff = HashSet.difference(set2, set1)
// @mutant TxHashSet.ts :: HashSet.isSubset(set1, set2) => HashSet.isSubset(set2, set1)
import * as Effect from "effect/Effect"
import * as Equal from "effect/Equal"
import * as Exit from "effect/Exit"
import * as Hash from "effect/Hash"
import * as HashSet from "effect/HashSet"
import * as TxHashSet from "effect/TxHashSet"
import { check, World } from "../../src/World.ts"

type Name = "a" | "b" | "c"
type Subset = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7

/** Values are equal by name, and all of them have the same hash. */
class Value implements Equal.Equal {
  readonly name: Name
  constructor(name: Name) {
    this.name = name
  }
  [Hash.symbol]() {
    return 1
  }
  [Equal.symbol](that: Equal.Equal): boolean {
    return that instanceof Value && that.name === this.name
  }
}

const world = new World()
const names: ReadonlyArray<Name> = ["a", "b", "c"]
const makePlain = (subset: Subset) =>
  HashSet.fromIterable(names.filter((_, index) => (subset >> index) % 2 === 1).map((name) => new Value(name)))

const show = (value: unknown) =>
  JSON.stringify(value, (_, part) => HashSet.isHashSet(part) ? Array.from(part as HashSet.HashSet<unknown>) : part)
const same = (name: string, found: Effect.Effect<unknown>, expected: unknown) => {
  const value = show(world.sync(found))
  check(value === show(expected), `${name}: ${value} instead of ${show(expected)}`)
}
const list = (all: string, value: Value) => all + value.name

/** Every operation answers and changes the set as `HashSet` does, and changes nothing in a transaction that fails. */
export const matchesHashSet = (subset: Subset, name: Name) => {
  const plain = makePlain(subset)
  const isName = (value: Value) => value.name === name
  const make = () => world.sync(TxHashSet.fromHashSet(plain))
  const changes = (
    label: string,
    change: (set: TxHashSet.TxHashSet<Value>) => Effect.Effect<unknown>,
    answer: unknown,
    next: HashSet.HashSet<Value>
  ) => {
    const set = make()
    const failed = world.syncExit(Effect.tx(Effect.andThen(change(set), Effect.fail("no"))))
    check(Exit.isFailure(failed) && set.ref.value === plain, `${label} changes nothing in a transaction that fails`)
    same(label, change(set), answer)
    same(label, TxHashSet.toHashSet(set), next)
  }
  changes("add", (set) => TxHashSet.add(set, new Value(name)), undefined, HashSet.add(plain, new Value(name)))
  changes(
    "remove",
    (set) => TxHashSet.remove(set, new Value(name)),
    HashSet.has(plain, new Value(name)),
    HashSet.remove(plain, new Value(name))
  )
  changes("clear", (set) => TxHashSet.clear(set), undefined, HashSet.empty())

  const set = make()
  same("has", TxHashSet.has(set, new Value(name)), HashSet.has(plain, new Value(name)))
  same("size", TxHashSet.size(set), HashSet.size(plain))
  same("isEmpty", TxHashSet.isEmpty(set), HashSet.isEmpty(plain))
  same("isNonEmpty", TxHashSet.isNonEmpty(set), !HashSet.isEmpty(plain))
  same("some", TxHashSet.some(set, isName), HashSet.some(plain, isName))
  same("every", TxHashSet.every(set, isName), HashSet.every(plain, isName))
  same("reduce", TxHashSet.reduce(set, "", list), HashSet.reduce(plain, "", list))
  same("filter", Effect.flatMap(TxHashSet.filter(set, isName), TxHashSet.toHashSet), HashSet.filter(plain, isName))
  const rename = (value: Value) => isName(value) ? new Value("a") : value
  same("map", Effect.flatMap(TxHashSet.map(set, rename), TxHashSet.toHashSet), HashSet.map(plain, rename))
  check(set.ref.value === plain, "reading leaves the set as it is")
}

/** Union, intersection and difference return a new set. */
export const combines = (left: Subset, right: Subset) => {
  const a = makePlain(left)
  const b = makePlain(right)
  const set = world.sync(TxHashSet.fromHashSet(a))
  const other = world.sync(TxHashSet.fromHashSet(b))
  const combined = (effect: Effect.Effect<TxHashSet.TxHashSet<Value>>) => Effect.flatMap(effect, TxHashSet.toHashSet)
  same("union", combined(TxHashSet.union(set, other)), HashSet.union(a, b))
  same("intersection", combined(TxHashSet.intersection(set, other)), HashSet.intersection(a, b))
  same("difference", combined(TxHashSet.difference(set, other)), HashSet.difference(a, b))
  same("isSubset", TxHashSet.isSubset(set, other), HashSet.isSubset(a, b))
  same("isSubset by bits", TxHashSet.isSubset(set, other), (left & right) === left)
  check(set.ref.value === a && other.ref.value === b, "leaves both sets as they are")
}

/** Each law makes its own values, and the ids of fibers that it uses up don't matter to the others. @view */
export const oneState = () => 0
