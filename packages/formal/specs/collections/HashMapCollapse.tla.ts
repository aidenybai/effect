// @mutant internal/hashMap.ts :: const remaining = this.children[idx === 0 ? 1 : 0] => const remaining = this.children[idx]
// @mutant internal/hashMap.ts :: return new IndexedNode(edit, newBitmap, removeAt(this.children, idx)) => return new IndexedNode(edit, this.bitmap, removeAt(this.children, idx))
import * as HashMap from "effect/HashMap"
import { describe, type Keyed, lookup, makeKeys, ownNodes, readsAgree } from "./hashMapSupport.ts"

/**
 * One version changes, and the other keeps what it published. The hashes of the first two keys are equal, and the
 * third shares their first level, so a removal leaves a node with one child on each level.
 */
type KeyIndex = 0 | 1 | 2

const { read, written } = makeKeys([1, 1, 33])

const versions: [Keyed, Keyed] = [HashMap.empty(), HashMap.empty()]
let isOpen = false
let expected = [0, 0, 0]
let published = [0, 0, 0]

export const set = (key: KeyIndex) => {
  versions[0] = HashMap.set(versions[0], written[key], 1)
  expected = expected.with(key, 1)
}

export const overwrite = () => {
  versions[0] = HashMap.set(versions[0], written[0], 2)
  expected = expected.with(0, 2)
}

export const remove = (key: KeyIndex) => {
  versions[0] = HashMap.remove(versions[0], read[key])
  expected = expected.with(key, 0)
}

export const begin = () => {
  if (isOpen) return
  versions[1] = versions[0]
  published = expected
  versions[0] = HashMap.beginMutation(versions[0])
  isOpen = true
}

export const end = () => {
  if (!isOpen) return
  versions[0] = HashMap.endMutation(versions[0])
  isOpen = false
}

export const holdsWhatWasWritten = () => read.every((key, index) => lookup(versions[0], key) === expected[index])

export const readsAgreeOnEach = () => versions.every((map) => readsAgree(map, read))

export const transientsOwnTheirNodes = () => ownNodes(versions)

export const publishedStays = () => read.every((key, index) => lookup(versions[1], key) === published[index])

/** @view */
export const view = () => `${describe(versions)} ${expected} ${published}`
