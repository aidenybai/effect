// @mutant internal/hashSet.ts :: result = HashMap.set(result, f(value), true) => result = HashMap.set(result, value as any, true)
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as HashSet from "effect/HashSet"
import { check } from "../../src/World.ts"
import { type Key, makeKeys } from "./hashMapSupport.ts"

/** The first two members have the same hash, and the third shares its first level. */
const { read, written } = makeKeys([1, 1, 33])

const ids = (set: HashSet.HashSet<Key>) => Array.from(set, (key) => key.id)

/** tla-ts takes a minute to report a failure of an action with parameters, and seconds for this one. */
export const largest = () => {
  equalsByMembers([true, true, true], [true, true, true])
  transforms([true, true, true])
}

/** `Equal` compares the members, whatever the order in which they went in. The hashes stay out of the state. */
export const equalsByMembers = (left: [boolean, boolean, boolean], right: [boolean, boolean, boolean]) => {
  const make = (members: Array<boolean>, keys: Array<Key>) =>
    HashSet.fromIterable(keys.filter((key) => members[key.id]))
  const [self, that] = [make(left, written), make(right, read.toReversed())]
  const isSame = left.every((has, id) => has === right[id])
  check(Equal.equals(self, that) === isSame, "Equal compares members")
  if (isSame) check(Hash.hash(self) === Hash.hash(that), "equal sets have equal hashes")
}

export const transforms = (members: [boolean, boolean, boolean]) => {
  const self = HashSet.fromIterable(written.filter((key) => members[key.id]))
  const list = [0, 1, 2].filter((id) => members[id])
  const agrees = (actual: Iterable<number>, expected: Array<number>, operation: string) =>
    check(Array.from(actual).sort().join() === expected.join(), operation)
  agrees(ids(HashSet.filter(self, (key) => key.id > 0)), list.filter((id) => id > 0), "filter")
  agrees(HashSet.map(self, (key) => key.id >> 1), [...new Set(list.map((id) => id >> 1))], "map merges equal results")
  check(HashSet.some(self, (key) => key.id === 1) === members[1], "some")
  check(HashSet.every(self, (key) => key.id === 1) === list.every((id) => id === 1), "every")
  check(HashSet.reduce(self, 0, (sum, key) => sum + key.id) === list.reduce((sum, id) => sum + id, 0), "reduce")
}
