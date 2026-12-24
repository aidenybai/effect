// @mutant JsonPatch.ts :: for (let i = len1 - 1; i >= len2; i--) { => for (let i = len2; i < len1; i++) {
// @mutant JsonPatch.ts :: const keyPath = `${path}/${escapeToken(key)}` => const keyPath = `${path}/${key}`
// @mutant JsonPatch.ts :: const maxIndex = op.op === "add" ? parent.length : parent.length - 1 => const maxIndex = parent.length
import * as JsonPatch from "effect/JsonPatch"
import type * as Schema from "effect/Schema"
import { check } from "../../src/World.ts"

type Json = Schema.Json

/** The same text for the same value, whatever the order of the keys. */
const describe = (value: Json): string => {
  if (Array.isArray(value)) return `[${value.map(describe).join()}]`
  if (typeof value !== "object" || value === null) return JSON.stringify(value)
  const keys = Object.keys(value).sort()
  return `{${keys.map((key) => `${JSON.stringify(key)}:${describe((value as any)[key])}`).join()}}`
}

const checkRoundTrip = (before: Json, after: Json) => {
  const [first, second] = [describe(before), describe(after)]
  const patch = JsonPatch.get(before, after)
  check(describe(JsonPatch.apply(patch, before)) === second, "the patch turns before into after")
  check(describe(before) === first && describe(after) === second, "neither value changes")
  check((patch.length === 0) === (first === second), "only equal values have an empty patch")
}

const checkAll = (values: ReadonlyArray<Json>) => {
  for (const before of values) for (const after of values) checkRoundTrip(before, after)
}

const lists = (items: ReadonlyArray<Json>, length: number): Array<Array<Json>> => {
  const found: Array<Array<Json>> = [[]]
  for (let index = 0; index < found.length; index++) {
    if (found[index].length < length) { for (const item of items) found.push([...found[index], item]) }
  }
  return found
}

/** Every object with some of the keys, each with one of the values. */
const objects = (keys: ReadonlyArray<string>, values: ReadonlyArray<Json>): Array<Json> =>
  keys.reduce<Array<string>>(
    (found, key) =>
      found.flatMap((entries) => [
        entries,
        ...values.map((value) =>
          `${entries}${entries === "" ? "" : ","}${JSON.stringify(key)}:${JSON.stringify(value)}`
        )
      ]),
    [""]
  ).map((entries) => JSON.parse(`{${entries}}`))

export const patchesArrays = () => checkAll(lists([0, 1], 3))

export const patchesNested = () => {
  const inner: Array<Json> = [null, 0, [], [0], [0, 1], {}, { a: 0 }, { a: [0] }]
  checkAll([
    ...inner,
    ...inner.map((value) => [value]),
    ...inner.map((value) => ({ a: value })),
    ...inner.map((value) => [0, value])
  ])
}

/** Keys that a pointer has to escape, that look like an index, and that JavaScript treats in its own way. */
export const patchesKeys = () => {
  checkAll(objects(["a/b", "a~1b", "~"], [0, 1]))
  checkAll(objects(["", "0", "-", "__proto__"], [{}]))
}

const fails = (evaluate: () => unknown) => {
  try {
    evaluate()
    return false
  } catch {
    return true
  }
}

/** Each operation on an array does what RFC 6902 says, at each place inside and outside it. */
export const editsArrays = () => {
  for (const items of lists([0, 1], 3)) {
    for (let index = 0; index <= 4; index++) {
      const path = `/${index}`
      const add = () => JsonPatch.apply([{ op: "add", path, value: 9 }], items)
      const remove = () => JsonPatch.apply([{ op: "remove", path }], items)
      const replace = () => JsonPatch.apply([{ op: "replace", path, value: 9 }], items)
      check(fails(add) === index > items.length, "add takes an index up to the length")
      check(fails(remove) === index >= items.length, "remove needs an item")
      check(fails(replace) === index >= items.length, "replace needs an item")
      if (index <= items.length) check(describe(add()) === describe(items.toSpliced(index, 0, 9)), "add")
      if (index >= items.length) continue
      check(describe(remove()) === describe(items.toSpliced(index, 1)), "remove")
      check(describe(replace()) === describe(items.with(index, 9)), "replace")
    }
    const appended = JsonPatch.apply([{ op: "add", path: "/-", value: 9 }], items)
    check(describe(appended) === describe([...items, 9]), "- adds at the end")
    for (const path of ["/01", "/-1", "/1e0", "/ 1", "/", "/~", "0"]) {
      check(fails(() => JsonPatch.apply([{ op: "add", path, value: 9 }], items)), "an index has only digits")
    }
  }
}
