// @mutant internal/hashSet.ts :: if (has(that, value as any)) { => if (!has(that, value as any)) {
// @mutant internal/hashSet.ts :: return HashMap.has(map, value) ? makeImpl(HashMap.remove(map, value)) : self => return HashMap.has(map, value) ? self : makeImpl(HashMap.remove(map, value))
import * as HashSet from "effect/HashSet"
import { describe, type Key, makeKeys } from "./hashMapSupport.ts"

/** The first two members have the same hash, and the third shares its first level. */
type Version = 0 | 1
type Member = 0 | 1 | 2

const { read, written } = makeKeys([1, 1, 33])
const empty = HashSet.empty<Key>()
const sets = [empty, empty]
let expected: Array<Array<boolean>> = [[false, false, false], [false, false, false]]

const store = (version: Version, result: HashSet.HashSet<Key>, members: Array<boolean>) => {
  sets[version] = result
  expected = expected.with(version, members)
}

export const add = (self: Version, result: Version, member: Member) =>
  store(result, HashSet.add(sets[self], written[member]), expected[self].with(member, true))

export const remove = (self: Version, result: Version, member: Member) =>
  store(result, HashSet.remove(sets[self], read[member]), expected[self].with(member, false))

export const union = (self: Version, that: Version, result: Version) =>
  store(result, HashSet.union(sets[self], sets[that]), expected[self].map((has, id) => has || expected[that][id]))

export const intersection = (self: Version, that: Version, result: Version) =>
  store(
    result,
    HashSet.intersection(sets[self], sets[that]),
    expected[self].map((has, id) => has && expected[that][id])
  )

export const difference = (self: Version, that: Version, result: Version) =>
  store(
    result,
    HashSet.difference(sets[self], sets[that]),
    expected[self].map((has, id) => has && !expected[that][id])
  )

const ids = (set: HashSet.HashSet<Key>) => Array.from(set, (key) => key.id)

export const readsAgree = () =>
  sets.every((set, version) => {
    const members = expected[version]
    return read.every((key, id) => HashSet.has(set, key) === members[id]) &&
      HashSet.size(set) === members.filter(Boolean).length &&
      HashSet.isEmpty(set) === !members.includes(true) &&
      ids(set).length === HashSet.size(set) &&
      ids(set).every((id) => members[id])
  })

export const isSubset = () =>
  HashSet.isSubset(sets[0], sets[1]) === expected[0].every((has, id) => !has || expected[1][id])

/** @view */
export const view = () => `${describe(sets.map((set: any) => set._map ?? set.keyMap))} ${expected}`

/** @refines ./HashSet.tla */
export const refinesHashSet = () => ({ sets: sets.map((set) => new Set(ids(set))) })
