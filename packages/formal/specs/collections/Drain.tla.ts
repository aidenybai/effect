// @mutant internal/hashMap.ts :: return new HashMapImpl(false, impl._edit, newRoot, impl._size - 1) => return self
// @mutant MutableHashMap.ts :: self.backing.delete(bkey) => self.backing.has(bkey)
import * as HashMap from "effect/HashMap"
import * as HashSet from "effect/HashSet"
import * as MutableHashMap from "effect/MutableHashMap"
import * as MutableHashSet from "effect/MutableHashSet"
import * as Trie from "effect/Trie"
import { type Key, makeKeys } from "./hashMapSupport.ts"

/** A loop removes the first entry of a collection until none is left. */
type Kind = "HashMap" | "transient HashMap" | "HashSet" | "MutableHashMap" | "MutableHashSet" | "Trie"

const { read, written } = makeKeys([1, 1, 33])
const words = ["b", "ba", "a"]

interface Collection {
  readonly left: () => Array<number>
  readonly remove: (id: number) => void
}

const make = (kind: Kind, ids: Array<number>): Collection => {
  const keys = ids.map((id) => written[id])
  switch (kind) {
    case "HashMap":
    case "transient HashMap": {
      let map = HashMap.fromIterable(keys.map((key) => [key, 1] as const))
      if (kind === "transient HashMap") map = HashMap.beginMutation(map)
      return {
        left: () => Array.from(map, ([key]) => key.id),
        remove: (id) => {
          map = HashMap.remove(map, read[id])
        }
      }
    }
    case "HashSet": {
      let set = HashSet.fromIterable(keys)
      return {
        left: () => Array.from(set, (key) => key.id),
        remove: (id) => {
          set = HashSet.remove(set, read[id])
        }
      }
    }
    case "MutableHashMap": {
      const map = MutableHashMap.fromIterable(keys.map((key) => [key, 1] as const))
      return {
        left: () => Array.from(map, ([key]) => key.id),
        remove: (id) => MutableHashMap.remove(map, read[id])
      }
    }
    case "MutableHashSet": {
      const set = MutableHashSet.fromIterable<Key>(keys)
      return {
        left: () => Array.from(set, (key) => key.id),
        remove: (id) => MutableHashSet.remove(set, read[id])
      }
    }
    case "Trie": {
      let trie = Trie.fromIterable(ids.map((id) => [words[id], 1] as const))
      return {
        left: () => Array.from(trie, ([key]) => words.indexOf(key)),
        remove: (id) => {
          trie = Trie.remove(trie, words[id])
        }
      }
    }
  }
}

let collection: Collection | undefined
let left: Array<number> = []
let isRunning = false

/** Chooses a collection and the order in which its entries go in. */
export const start = (kind: Kind, order: [0 | 1 | 2, 0 | 1 | 2, 0 | 1 | 2], count: 0 | 1 | 2 | 3) => {
  if (isRunning || new Set(order).size !== 3) return
  collection = make(kind, order.slice(0, count))
  left = collection.left()
  isRunning = true
}

/**
 * Nothing holds a running loop back.
 *
 * @fair
 */
export const removeFirst = () => {
  if (collection === undefined || left.length === 0) return
  collection.remove(left[0])
  left = collection.left()
}

const isEmpty = () => left.length === 0

/** @leadsTo isEmpty */
export const drains = () => isRunning

/** @refines ./Drain.tla */
export const refinesDrain = () => ({ left: new Set(left), running: isRunning })
