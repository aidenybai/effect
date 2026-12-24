// @mutant internal/trie.ts :: count -= 1 => count -= 0
// @mutant internal/trie.ts :: child.value === undefined && child.left === undefined && child.mid === undefined && child.right === undefined => child.value === undefined && child.left === undefined && child.mid === undefined
import * as Trie from "effect/Trie"
import { describe, readsAgree } from "./trieSupport.ts"

/** Words whose nodes hang to the left, to the right and below, so each order of insertions makes other nodes. */
type WordIndex = 0 | 1 | 2 | 3 | 4

const words = ["b", "a", "c", "ba", "bab"]

let trie = Trie.empty<number>()
let expected = [0, 0, 0, 0, 0]

export const insert = (word: WordIndex) => {
  trie = Trie.insert(trie, words[word], 1)
  expected = expected.with(word, 1)
}

export const remove = (word: WordIndex) => {
  trie = Trie.remove(trie, words[word])
  expected = expected.with(word, 0)
}

export const modify = (word: WordIndex) => {
  trie = Trie.modify(trie, words[word], (value) => 3 - value)
  if (expected[word] !== 0) expected = expected.with(word, 3 - expected[word])
}

export const readsHold = () => readsAgree(trie, words, expected)

/** @view */
export const view = () => `${describe(trie)} ${expected}`
