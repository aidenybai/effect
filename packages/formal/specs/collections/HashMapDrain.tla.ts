// @mutant internal/hashMap.ts :: return new HashMapImpl(false, impl._edit, newRoot, impl._size - 1) => return self
import * as HashMap from "effect/HashMap"
import { type Keyed, makeKeys } from "./hashMapSupport.ts"

/** A loop removes the first entry of a map until none is left. */
type KeyIndex = 0 | 1 | 2

const { read, written } = makeKeys([1, 1, 33])

let map: Keyed = HashMap.empty()
let isDraining = false

export const set = (key: KeyIndex) => {
  if (!isDraining) map = HashMap.set(map, written[key], 1)
}

export const start = (isTransient: boolean) => {
  if (isDraining) return
  isDraining = true
  if (isTransient) map = HashMap.beginMutation(map)
}

/**
 * Nothing holds a running loop back.
 *
 * @fair
 */
export const removeFirst = () => {
  if (!isDraining) return
  for (const [key] of map) {
    map = HashMap.remove(map, read[key.id])
    return
  }
}

const isEmpty = () => HashMap.isEmpty(map) && Array.from(map).length === 0

/** @leadsTo isEmpty */
export const drains = () => isDraining
