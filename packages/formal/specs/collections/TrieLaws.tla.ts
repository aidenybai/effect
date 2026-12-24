// @mutant internal/trie.ts :: Result.isSuccess(result) ? insert(trie, key, result.success) : trie => Result.isSuccess(result) ? insert(trie, key, value as any) : trie
// @mutant internal/trie.ts :: Option.isSome(option) ? insert(trie, key, option.value) : trie => Option.isSome(option) ? insert(trie, key, option.value) : empty()
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import * as Trie from "effect/Trie"
import { check } from "../../src/World.ts"
import { readsAgree } from "./trieSupport.ts"

/** The value of each word, where 0 is no value. */
type Values = [0 | 1, 0 | 1 | 2, 0 | 1, 0 | 1 | 2]

const words = ["", "b", "ba", "a"]

const entries = (values: ReadonlyArray<number>) =>
  words.map((word, index): [string, number] => [word, values[index]]).filter(([, value]) => value !== 0)

/** tla-ts takes a minute to report a failure of an action with parameters, and seconds for this one. */
export const largest = () => {
  equalsByContent([1, 2, 1, 2], [1, 2, 1, 2])
  transforms([1, 2, 1, 2])
  combines([1, 2, 1, 2], [1, 1, 0, 1])
}

/** Tries with the same words and values are equal, whatever the order in which the words went in. */
export const equalsByContent = (left: Values, right: Values) => {
  const self = Trie.fromIterable(entries(left))
  const that = Trie.fromIterable(entries(right).toReversed())
  const isSame = left.every((value, index) => value === right[index])
  check(Equal.equals(self, that) === isSame, "Equal compares words and values")
  if (isSame) check(Hash.hash(self) === Hash.hash(that), "equal tries have equal hashes")
}

export const transforms = (values: Values) => {
  const self = Trie.fromIterable(entries(values))
  const agrees = (actual: Trie.Trie<number>, f: (value: number, word: string) => number, operation: string) =>
    check(readsAgree(actual, words, values.map((value, index) => value === 0 ? 0 : f(value, words[index]))), operation)
  agrees(Trie.map(self, (value, word) => value + word.length), (value, word) => value + word.length, "map")
  agrees(
    Trie.filter(self, (value, word) => value + word.length > 1),
    (value, word) => value + word.length > 1 ? value : 0,
    "filter"
  )
  agrees(
    Trie.filterMap(self, (value, word) => word === "b" ? Result.fail(value) : Result.succeed(value + 1)),
    (value, word) => word === "b" ? 0 : value + 1,
    "filterMap"
  )
  agrees(
    Trie.compact(Trie.map(self, (value) => value === 2 ? Option.none() : Option.some(value))),
    (value) => value === 2 ? 0 : value,
    "compact"
  )
  const visited: Array<string> = []
  Trie.forEach(self, (value, word) => visited.push(word + value))
  const listed = Trie.toEntries(self).map(([word, value]) => word + value)
  check(visited.join() === listed.join(), "forEach visits the entries in order")
  check(
    Trie.reduce(self, "", (all, value, word) => `${all},${word}${value}`) === listed.map((x) => `,${x}`).join(""),
    "reduce visits the entries in order"
  )
}

export const combines = (left: Values, right: Values) => {
  const self = Trie.fromIterable(entries(left))
  check(
    readsAgree(Trie.insertMany(self, entries(right)), words, left.map((value, index) => right[index] || value)),
    "insertMany"
  )
  check(
    readsAgree(
      Trie.removeMany(self, entries(right).map(([word]) => word)),
      words,
      left.map((value, index) => right[index] === 0 ? value : 0)
    ),
    "removeMany"
  )
}
