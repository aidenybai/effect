// @mutant MutableHashMap.ts :: bucket.splice(i, 1) => bucket.splice(0, 1)
// @mutant MutableHashMap.ts :: self.backing.set(refKey, value) => self.backing.set(key, value)
// @mutant MutableHashMap.ts :: self.buckets.clear() => self.buckets.size
import * as MutableHashMap from "effect/MutableHashMap"
import * as Option from "effect/Option"
import { makeKeys } from "./hashMapSupport.ts"

/**
 * The keys of the first two classes are objects with the same hash, and each has two copies. The key of the third
 * class is a string.
 */
type Ref = 0 | 1 | 2 | 3 | 4
type Value = 1 | 2

const { read, written } = makeKeys([1, 1])
const refs = [written[0], read[0], written[1], read[1], "simple"]
const classes = [0, 0, 1, 1, 2]
const names = [[1, 1], [1, 2], [2, 1], [2, 2], [3, 1]]

const map = MutableHashMap.empty<unknown, number>()
let expected = [0, 0, 0]

export const set = (ref: Ref, value: Value) => {
  MutableHashMap.set(map, refs[ref], value)
  expected = expected.with(classes[ref], value)
}

export const remove = (ref: Ref) => {
  MutableHashMap.remove(map, refs[ref])
  expected = expected.with(classes[ref], 0)
}

export const modifyAt = (ref: Ref, next: 0 | Value) => {
  MutableHashMap.modifyAt(map, refs[ref], () => next === 0 ? Option.none() : Option.some(next))
  expected = expected.with(classes[ref], next)
}

export const swap = (ref: Ref) => {
  MutableHashMap.modify(map, refs[ref], (value) => 3 - value)
  if (expected[classes[ref]] !== 0) expected = expected.with(classes[ref], 3 - expected[classes[ref]])
}

export const clear = () => {
  MutableHashMap.clear(map)
  expected = [0, 0, 0]
}

export const readsAgree = () => {
  const size = expected.filter((value) => value !== 0).length
  return refs.every((key, ref) =>
    Option.getOrElse(MutableHashMap.get(map, key), () => 0) === expected[classes[ref]] &&
    MutableHashMap.has(map, key) === (expected[classes[ref]] !== 0)
  ) &&
    MutableHashMap.size(map) === size &&
    MutableHashMap.isEmpty(map) === (size === 0) &&
    Array.from(map).length === size &&
    Array.from(map).every(([key, value]) => expected[classes[refs.indexOf(key as string)]] === value)
}

const nameOf = (key: unknown) => names[refs.indexOf(key as string)]

/** @refines ./MutableHashMap.tla */
export const refinesMutableHashMap = () => ({
  backing: new Map(refs.map((key, ref) => [names[ref], map.backing.get(key) ?? 0])),
  buckets: [new Set((map.buckets.get(1) ?? []).map(nameOf)), new Set(), new Set()]
})
