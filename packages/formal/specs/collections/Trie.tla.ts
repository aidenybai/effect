// @mutant internal/trie.ts :: ? self : makeImpl((self as TrieImpl<V>)._root, undefined) => ? self : makeImpl((self as TrieImpl<V>)._root, (self as TrieImpl<V>)._empty)
// @mutant internal/trie.ts :: const removeNode = nStack[nStack.length - 1] => const removeNode = nStack[nStack.length - 1]; removeNode.value = undefined
import * as Trie from "effect/Trie"
import { describe, readsAgree } from "./trieSupport.ts"

/** One trie changes, and the other keeps what it published. */
type WordIndex = 0 | 1 | 2 | 3

const words = ["", "a", "ab", "b"]
const letters = [[], [1], [1, 2], [2]]

let trie = Trie.empty<number>()
let published = trie
let expected = [0, 0, 0, 0]
let expectedPublished = expected

export const insert = (word: WordIndex) => {
  trie = Trie.insert(trie, words[word], 1)
  expected = expected.with(word, 1)
}

export const overwrite = () => {
  trie = Trie.insert(trie, words[2], 2)
  expected = expected.with(2, 2)
}

export const remove = (word: WordIndex) => {
  trie = Trie.remove(trie, words[word])
  expected = expected.with(word, 0)
}

export const publish = () => {
  published = trie
  expectedPublished = expected
}

export const readsHold = () => readsAgree(trie, words, expected)

export const publishedStays = () => readsAgree(published, words, expectedPublished)

/** @view */
export const view = () => `${describe(trie)} ${describe(published)} ${expected} ${expectedPublished}`

const values = (self: Trie.Trie<number>) =>
  new Map(letters.map((word, index) => [word, new Map(self).get(words[index]) ?? 0]))

/** @refines ./TrieWords.tla */
export const refinesTrie = () => ({ trie: values(trie), published: values(published) })
