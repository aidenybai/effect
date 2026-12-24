// @mutant internal/hashMap.ts :: bitmap |= bit => bitmap |= bit << 1
// @mutant internal/hashMap.ts :: nodes[i] = children[j++] => nodes[i] = children[++j]
// @mutant internal/hashMap.ts :: h ^= entryHash(entries[i][0], entries[i][1]) => h = entryHash(entries[i][0], entries[i][1])
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as HashMap from "effect/HashMap"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"
import { type Keyed, lookup, makeKeys, readsAgree } from "./hashMapSupport.ts"

/** The values of three keys, where 0 means that the map doesn't have the key. */
type Contents = [0 | 1 | 2, 0 | 1 | 2, 0 | 1 | 2]

/** The first two keys have the same hash, and the third shares its first level. */
const { read, written } = makeKeys([1, 1, 33])

const build = (contents: Contents): Keyed =>
  contents.reduce<Keyed>(
    (map, value, id) => value === 0 ? map : HashMap.set(map, written[id], value),
    HashMap.empty()
  )

/** The same map, reached in the other order and after removals, so that its nodes differ. */
const detour = (contents: Contents): Keyed => {
  let map: Keyed = HashMap.fromIterable(read.toReversed().map((key) => [key, 3] as const))
  for (const id of [2, 1, 0]) {
    map = contents[id] === 0 ? HashMap.remove(map, read[id]) : HashMap.set(map, read[id], contents[id])
  }
  return map
}

const holds = (map: Keyed, expected: ReadonlyArray<number>, operation: string) =>
  check(
    readsAgree(map, read) && read.every((key, id) => lookup(map, key) === expected[id]),
    `${operation} gives ${expected}`
  )

/** tla-ts takes a minute to report a failure of an action with parameters, and seconds for this one. */
export const largest = () => {
  equalsByContent([2, 1, 1], [2, 1, 1])
  resizes(18, 7, true, false)
}

export const equalsByContent = (left: Contents, right: Contents) => {
  const [self, that] = [build(left), detour(right)]
  const isSame = left.every((value, id) => value === right[id])
  check(Equal.equals(self, that) === isSame && Equal.equals(that, self) === isSame, "Equal compares contents")
  if (isSame) check(Hash.hash(self) === Hash.hash(that), "equal maps have equal hashes")
}

export const combines = (left: Contents, right: Contents) => {
  const [self, that] = [build(left), detour(right)]
  holds(HashMap.union(self, that), left.map((value, id) => right[id] || value), "union")
  holds(HashMap.setMany(self, HashMap.entries(that)), left.map((value, id) => right[id] || value), "setMany")
  holds(HashMap.removeMany(self, HashMap.keys(that)), left.map((value, id) => right[id] ? 0 : value), "removeMany")
  holds(self, left, "an operation leaves its first argument alone, which")
  holds(that, right, "an operation leaves its second argument alone, which")
}

export const transforms = (contents: Contents) => {
  for (const self of [build(contents), detour(contents)]) {
    const odd = contents.map((value) => value % 2 === 1 ? value : 0)
    holds(
      HashMap.map(self, (value, key) => value * 10 + key.id),
      contents.map((value, id) => value && value * 10 + id),
      "map"
    )
    holds(HashMap.filter(self, (value) => value % 2 === 1), odd, "filter")
    holds(
      HashMap.filterMap(self, (value) => value % 2 === 1 ? Result.succeed(value + 1) : Result.fail(value)),
      odd.map((value) => value && value + 1),
      "filterMap"
    )
    holds(
      HashMap.compact(HashMap.map(self, (value) => value % 2 === 1 ? Option.some(value) : Option.none())),
      odd,
      "compact"
    )
    holds(
      HashMap.flatMap(self, (value, key) => HashMap.make([key, value + 1])),
      contents.map((value) => value && value + 1),
      "flatMap"
    )
    const total = contents.reduce<number>((sum, value) => sum + value, 0)
    check(HashMap.reduce(self, 0, (sum, value) => sum + value) === total, "reduce sees each value once")
    let sum = 0
    HashMap.forEach(self, (value) => {
      sum += value
    })
    check(sum === total, "forEach sees each value once")
    check(HashMap.some(self, (value) => value === 2) === contents.includes(2), "some")
    check(HashMap.every(self, (value) => value === 2) === contents.every((value) => value !== 1), "every")
    check(Option.isSome(HashMap.findFirst(self, (value) => value === 2)) === contents.includes(2), "findFirst")
    check(HashMap.hasBy(self, (value) => value === 2) === contents.includes(2), "hasBy")
    check(HashMap.isEmpty(self) === (total === 0), "isEmpty")
    holds(self, contents, "an operation leaves its argument alone, which")
  }
}

/** `modifyAt` with a function that keeps, changes or removes the value. */
export const modifies = (contents: Contents, id: 0 | 1 | 2, next: 0 | 1 | 2) => {
  const self = build(contents)
  let seen = -1
  const changed = HashMap.modifyAt(self, read[id], (current) => {
    seen = Option.getOrElse(current, () => 0)
    return next === 0 ? Option.none() : Option.some(next)
  })
  check(seen === contents[id], "modifyAt passes the current value")
  holds(changed, contents.with(id, next), "modifyAt")
  holds(
    HashMap.modify(self, read[id], (value) => value + 1),
    contents.with(id, contents[id] && (contents[id] + 1) as 1),
    "modify"
  )
  holds(
    HashMap.mutate(self, (draft) => {
      HashMap.remove(draft, read[id])
      if (next !== 0) HashMap.set(draft, read[id], next)
    }),
    contents.with(id, next),
    "mutate"
  )
  holds(self, contents, "an operation leaves its argument alone, which")
}

const wide = makeKeys([...Array.from({ length: 18 }, (_, index) => index), 3 + 32, 3])

type Count = 0 | 1 | 7 | 8 | 9 | 15 | 16 | 17 | 18

/**
 * A node with more than 16 children becomes an array, and turns back below 8. The map grows to `high` keys and
 * shrinks to `low`, with two more keys that share the slot of the fourth.
 */
export const resizes = (high: Count, low: Count, isTransient: boolean, isReversed: boolean) => {
  const count = wide.read.length
  let map: Keyed = HashMap.empty()
  const expected = wide.read.map(() => 0)
  const agrees = (self: Keyed, contents: ReadonlyArray<number>) =>
    readsAgree(self, wide.read) && wide.read.every((key, id) => lookup(self, key) === contents[id])
  const step = (id: number, value: number) => {
    map = value === 0 ? HashMap.remove(map, wide.read[id]) : HashMap.set(map, wide.written[id], value)
    expected[id] = value
  }
  if (isTransient) map = HashMap.beginMutation(map)
  for (let id = 0; id < high; id++) step(isReversed ? high - 1 - id : id, 1)
  step(count - 1, 1)
  step(count - 2, 1)
  check(agrees(map, expected), "a map that grew holds its keys")

  const published = HashMap.endMutation(map)
  const before = [...expected]
  map = isTransient ? HashMap.beginMutation(published) : published
  for (let id = low; id < high; id++) {
    step(id, 0)
    check(HashMap.size(map) === expected.filter((value) => value !== 0).length, "a removal takes one key")
  }
  step(count - 2, 2)
  step(count - 1, 0)
  check(agrees(map, expected), "a map that shrank holds its keys")
  check(agrees(published, before), "a published map keeps its keys")

  const fresh = HashMap.fromIterable(wide.read.flatMap((key, id) => expected[id] === 0 ? [] : [[key, expected[id]]]))
  const result = HashMap.endMutation(map)
  check(Equal.equals(result, fresh) && Hash.hash(result) === Hash.hash(fresh), "the shape doesn't show in equality")
}
