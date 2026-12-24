import * as Option from "effect/Option"
import * as Trie from "effect/Trie"

export const compare = (left: string, right: string) => left < right ? -1 : left > right ? 1 : 0

/** Every read of the trie agrees with a list of the values that its words have, where 0 is no value. */
export const readsAgree = (
  trie: Trie.Trie<number>,
  words: ReadonlyArray<string>,
  expected: ReadonlyArray<number>
): boolean => {
  const entries = words
    .map((word, index) => [word, expected[index]] as const)
    .filter(([, value]) => value !== 0)
    .sort(([left], [right]) => compare(left, right))
  const same = (actual: Iterable<unknown>, wanted: Array<unknown>) =>
    JSON.stringify(Array.from(actual)) === JSON.stringify(wanted)
  return Trie.size(trie) === entries.length &&
    Trie.isEmpty(trie) === (entries.length === 0) &&
    same(trie, entries) &&
    same(Trie.keys(trie), entries.map(([word]) => word)) &&
    same(Trie.values(trie), entries.map(([, value]) => value)) &&
    words.every((word, index) => {
      const value = expected[index]
      const below = entries.filter(([other]) => other.startsWith(word))
      const longest = entries.filter(([other]) => word.startsWith(other)).at(-1)
      return Option.getOrElse(Trie.get(trie, word), () => 0) === value &&
        Trie.has(trie, word) === (value !== 0) &&
        same(Trie.entriesWithPrefix(trie, word), below) &&
        same(Option.toArray(Trie.longestPrefixOf(trie, word)), longest === undefined ? [] : [longest])
    })
}

const shape = (node: any): string =>
  node === undefined
    ? "-"
    : `(${shape(node.left)}${node.key}${node.value?.value ?? ""}:${shape(node.mid)}${shape(node.right)})`

/** The nodes of a trie. Its operations read the count of no node but the root. */
export const describe = (trie: any): string =>
  `${trie._count}/${trie._root?.count}/${trie._empty?.value}${shape(trie._root)}`
