// @mutant internal/hashMap.ts :: this.entries[i] = [key, value] => this.entries[i] = [key, this.entries[i][1]]
// @mutant internal/hashMap.ts :: const remaining = this.entries[idx === 0 ? 1 : 0] => const remaining = this.entries[idx === 0 ? 0 : 1]
// @mutant internal/hashMap.ts :: const newEntries = this.entries.slice() => const newEntries = this.entries
import * as HashMap from "effect/HashMap"
import { describe, type Keyed, lookup, makeKeys, ownNodes, readsAgree } from "./hashMapSupport.ts"

/** Every operation on two versions of a map, with two keys whose hashes are equal. */
type Version = 0 | 1
type KeyIndex = 0 | 1
type Value = 1 | 2

const { read, written } = makeKeys([1, 1])

const versions: [Keyed, Keyed] = [HashMap.empty(), HashMap.empty()]
const open = [false, false]
const expected = [[0, 0], [0, 0]]

/** An open version changes in place, so its result has no other place to go to. */
const store = (from: Version, to: Version, result: Keyed, contents: Array<number>) => {
  versions[to] = result
  open[to] = open[from]
  expected[to] = contents
}

export const set = (from: Version, to: Version, key: KeyIndex, value: Value) => {
  if (open[from] && from !== to) return
  store(from, to, HashMap.set(versions[from], written[key], value), expected[from].with(key, value))
}

export const remove = (from: Version, to: Version, key: KeyIndex) => {
  if (open[from] && from !== to) return
  store(from, to, HashMap.remove(versions[from], read[key]), expected[from].with(key, 0))
}

export const begin = (from: Version, to: Version) => {
  versions[to] = HashMap.beginMutation(versions[from])
  open[to] = true
  expected[to] = expected[from]
}

export const end = (version: Version) => {
  if (!open[version]) return
  versions[version] = HashMap.endMutation(versions[version])
  open[version] = false
}

/** The refinement alone lets a step do nothing, or do what another operation does. */
export const holdsWhatWasWritten = () =>
  versions.every((map, version) => read.every((key, index) => lookup(map, key) === expected[version][index]))

export const readsAgreeOnEach = () => versions.every((map) => readsAgree(map, read))

export const transientsOwnTheirNodes = () => ownNodes(versions)

/** @view */
export const view = () => `${describe(versions)} ${JSON.stringify(expected)}`

/** @refines ./HashMap.tla */
export const refinesHashMap = () => ({
  map: versions.map((map) => [lookup(map, read[0]), lookup(map, read[1]), 0]),
  size: versions.map((map) => HashMap.size(map)),
  open: [...open]
})
