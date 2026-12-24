// @mutant MutableHashSet.ts :: (MutableHashMap.remove(self.keyMap, key), self) => (MutableHashMap.set(self.keyMap, key, false), self)
import * as MutableHashSet from "effect/MutableHashSet"
import { makeKeys } from "./hashMapSupport.ts"

/** The keys of `MutableHashMap.tla.ts`, each with the value 1. */
type Ref = 0 | 1 | 2 | 3 | 4

const { read, written } = makeKeys([1, 1])
const refs = [written[0], read[0], written[1], read[1], "simple"]
const classes = [0, 0, 1, 1, 2]
const names = [[1, 1], [1, 2], [2, 1], [2, 2], [3, 1]]

const set = MutableHashSet.empty<unknown>()
let expected = [false, false, false]

export const add = (ref: Ref) => {
  MutableHashSet.add(set, refs[ref])
  expected = expected.with(classes[ref], true)
}

export const remove = (ref: Ref) => {
  MutableHashSet.remove(set, refs[ref])
  expected = expected.with(classes[ref], false)
}

export const clear = () => {
  MutableHashSet.clear(set)
  expected = [false, false, false]
}

export const readsAgree = () => {
  const values = Array.from(set)
  return refs.every((key, ref) => MutableHashSet.has(set, key) === expected[classes[ref]]) &&
    MutableHashSet.size(set) === expected.filter(Boolean).length &&
    values.length === MutableHashSet.size(set) &&
    new Set(values).size === values.length &&
    Array.from(MutableHashSet.fromIterable(values)).every((value, index) => value === values[index])
}

/** @refines ./MutableHashMap.tla */
export const refinesMutableHashMap = () => ({
  backing: new Map(refs.map((key, ref) => [names[ref], set.keyMap.backing.has(key) ? 1 : 0])),
  buckets: [
    new Set((set.keyMap.buckets.get(1) ?? []).map((key) => names[refs.indexOf(key as string)])),
    new Set(),
    new Set()
  ]
})
