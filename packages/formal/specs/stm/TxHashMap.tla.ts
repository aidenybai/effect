// @mutant TxHashMap.ts :: HashMap.setMany(map, snapshot) => HashMap.fromIterable(snapshot)
// @mutant TxHashMap.ts :: return currentValue => return Option.map(currentValue, f)
// @mutant TxHashMap.ts :: HashMap.union(map, other) => HashMap.union(other, map)
import * as Effect from "effect/Effect"
import * as Equal from "effect/Equal"
import * as Exit from "effect/Exit"
import * as Hash from "effect/Hash"
import * as HashMap from "effect/HashMap"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import * as TxHashMap from "effect/TxHashMap"
import { check, World } from "../../src/World.ts"

type Name = "a" | "b" | "c"

/** Keys are equal by name, and all of them have the same hash. */
class Key implements Equal.Equal {
  readonly name: Name
  constructor(name: Name) {
    this.name = name
  }
  [Hash.symbol]() {
    return 1
  }
  [Equal.symbol](that: Equal.Equal): boolean {
    return that instanceof Key && that.name === this.name
  }
}

type Plain = HashMap.HashMap<Key, number>
type Tx = TxHashMap.TxHashMap<Key, number>

const world = new World()
const tx: Tx = world.sync(TxHashMap.empty())
let plain: Plain = HashMap.empty()

const toggle = (value: Option.Option<number>) => Option.isSome(value) ? Option.none<number>() : Option.some(1)
const isEven = (value: number) => value % 2 === 0

/** Each operation twice: the answer and the next map of a `HashMap`, and the `TxHashMap` operation. */
const operations = {
  set: [
    (map: Plain, key: Key, value: number) => [undefined, HashMap.set(map, key, value)] as const,
    (map: Tx, key: Key, value: number) => TxHashMap.set(map, key, value)
  ],
  remove: [
    (map: Plain, key: Key) => [HashMap.has(map, key), HashMap.remove(map, key)] as const,
    (map: Tx, key: Key) => TxHashMap.remove(map, key)
  ],
  modify: [
    (map: Plain, key: Key) => [HashMap.get(map, key), HashMap.modify(map, key, (value) => 1 - value)] as const,
    (map: Tx, key: Key) => TxHashMap.modify(map, key, (value) => 1 - value)
  ],
  modifyAt: [
    (map: Plain, key: Key) => [undefined, HashMap.modifyAt(map, key, toggle)] as const,
    (map: Tx, key: Key) => TxHashMap.modifyAt(map, key, toggle)
  ],
  setMany: [
    (map: Plain, key: Key, value: number) =>
      [undefined, HashMap.setMany(map, [[key, 0], [new Key("a"), value]])] as const,
    (map: Tx, key: Key, value: number) => TxHashMap.setMany(map, [[key, 0], [new Key("a"), value]])
  ],
  removeMany: [
    (map: Plain, key: Key) => [undefined, HashMap.removeMany(map, [key, new Key("b")])] as const,
    (map: Tx, key: Key) => TxHashMap.removeMany(map, [key, new Key("b")])
  ],
  union: [
    (map: Plain, key: Key, value: number) =>
      [undefined, HashMap.union(map, HashMap.make([key, value], [new Key("c"), 0]))] as const,
    (map: Tx, key: Key, value: number) => TxHashMap.union(map, HashMap.make([key, value], [new Key("c"), 0]))
  ],
  clear: [
    () => [undefined, HashMap.empty<Key, number>()] as const,
    (map: Tx) => TxHashMap.clear(map)
  ]
} satisfies {
  readonly [name: string]: readonly [
    (map: Plain, key: Key, value: number) => readonly [answer: unknown, next: Plain],
    (map: Tx, key: Key, value: number) => Effect.Effect<unknown>
  ]
}

/** Applies an operation to both maps, first in a transaction that fails: that one leaves the map as it is. */
export const apply = (operation: keyof typeof operations, name: Name, value: 0 | 1) => {
  const [onPlain, onTx] = operations[operation]
  if (value === 1 && onPlain.length < 3) return // It doesn't use the value.
  const before = tx.ref.value
  const failed = world.syncExit(Effect.tx(Effect.andThen(onTx(tx, new Key(name), value), Effect.fail("no"))))
  check(Exit.isFailure(failed) && tx.ref.value === before && Equal.equals(before, plain), "a failure changes nothing")

  const [answer, next] = onPlain(plain, new Key(name), value)
  const found = world.sync(onTx(tx, new Key(name), value) as Effect.Effect<unknown>)
  check(Equal.equals(found, answer), `${operation} answers as HashMap does`)
  check(Equal.equals(before, plain), `${operation} leaves the earlier map as it is`)
  plain = next
}

const show = (value: unknown) =>
  JSON.stringify(value, (_, part) => HashMap.isHashMap(part) ? HashMap.toEntries(part) : part)
const agree = (name: string, found: Effect.Effect<unknown>, expected: unknown) => {
  const value = world.sync(found)
  check(show(value) === show(expected), `${name}: ${show(value)} instead of ${show(expected)}`)
}

export const asks = (name: Name) => {
  const key = new Key(name)
  const isKey = (_: number, other: Key) => other.name === name
  agree("get", TxHashMap.get(tx, key), HashMap.get(plain, key))
  agree("has", TxHashMap.has(tx, key), HashMap.has(plain, key))
  agree("getHash", TxHashMap.getHash(tx, key, Hash.hash(key)), HashMap.get(plain, key))
  agree("hasHash", TxHashMap.hasHash(tx, key, Hash.hash(key)), HashMap.has(plain, key))
  agree("hasBy", TxHashMap.hasBy(tx, isKey), HashMap.has(plain, key))
  agree("some", TxHashMap.some(tx, isKey), HashMap.has(plain, key))
  agree("every", TxHashMap.every(tx, isKey), HashMap.every(plain, isKey))
  agree("findFirst", TxHashMap.findFirst(tx, isKey), HashMap.findFirst(plain, isKey))
}

export const reads = (_: 0) => {
  agree("snapshot", TxHashMap.snapshot(tx), plain)
  agree("size", TxHashMap.size(tx), HashMap.size(plain))
  agree("isEmpty", TxHashMap.isEmpty(tx), HashMap.isEmpty(plain))
  agree("isNonEmpty", TxHashMap.isNonEmpty(tx), !HashMap.isEmpty(plain))
  agree("keys", TxHashMap.keys(tx), Array.from(HashMap.keys(plain)))
  agree("values", TxHashMap.values(tx), HashMap.toValues(plain))
  agree("toValues", TxHashMap.toValues(tx), HashMap.toValues(plain))
  agree("entries", TxHashMap.entries(tx), HashMap.toEntries(plain))
  agree("toEntries", TxHashMap.toEntries(tx), HashMap.toEntries(plain))
  const list = (all: string, value: number, key: Key) => `${all}${key.name}${value}`
  agree("reduce", TxHashMap.reduce(tx, "", list), HashMap.reduce(plain, "", list))
  let visited = ""
  world.sync(TxHashMap.forEach(tx, (value, key) =>
    Effect.sync(() => {
      visited = list(visited, value, key)
    })))
  check(visited === HashMap.reduce(plain, "", list), "forEach visits every entry")
}

/** These return a new map and leave the old one alone. */
export const derives = (_: 0) => {
  const before = tx.ref.value
  const derive = <A>(name: string, found: Effect.Effect<TxHashMap.TxHashMap<Key, A>>, expected: unknown) => {
    const other = world.sync(found)
    agree(name, TxHashMap.snapshot(other), expected)
    world.sync(TxHashMap.clear(other))
    check(tx.ref.value === before, `${name} returns a map of its own`)
  }
  const half = (value: number) => isEven(value) ? Result.succeed(value / 2) : Result.fail("odd")
  derive(
    "map",
    TxHashMap.map(tx, (value, key) => key.name + value),
    HashMap.map(plain, (value, key) => key.name + value)
  )
  derive("filter", TxHashMap.filter(tx, isEven), HashMap.filter(plain, isEven))
  derive("filterMap", TxHashMap.filterMap(tx, half), HashMap.filterMap(plain, half))
  derive(
    "flatMap",
    TxHashMap.flatMap(tx, (value, key) => TxHashMap.make([key, value], [new Key("a"), value])),
    HashMap.flatMap(plain, (value, key) => HashMap.make([key, value], [new Key("a"), value]))
  )
  const options = world.sync(TxHashMap.map(tx, (value) => isEven(value) ? Option.some(value) : Option.none()))
  derive("compact", TxHashMap.compact(options), HashMap.filter(plain, isEven))
}

/**
 * Transactions here run alone, so ids of fibers and versions of refs don't matter. Nor does the order in which the keys
 * came: `isHashMap` compares it after every operation. @view
 */
export const contents = () => HashMap.toEntries(tx.ref.value).map(([key, value]) => key.name + value).sort()

/** The keys a, b and c are 1, 2 and 3 there. @refines ./TxHashMap.tla */
export const refinesTxHashMap = () => {
  const entries = HashMap.toEntries(tx.ref.value)
  const lookup = (name: Name) => entries.find(([key]) => key.name === name)?.[1] ?? 9
  return { map: { 1: lookup("a"), 2: lookup("b"), 3: lookup("c") } }
}

export const isHashMap = () => show(tx.ref.value) === show(plain)
