// @mutant Struct.ts :: const [nk, nv] = res => const [nk, nv] = Object.hasOwn(out, res[0]) ? [res[0], out[res[0]]] : res
// @mutant Struct.ts :: (!hasPropertyKey(keys, k) ? [k, v] : undefined) => (hasPropertyKey(keys, k) ? [k, v] : undefined)
// @mutant Struct.ts :: (Object.hasOwn(e, k) ? (e as any)[k](k, v) : [k, v]) => ([k, v])
import * as Struct from "effect/Struct"

type Key = 1 | 2 | 3
/** Nothing, or the new key and the new value in one number. */
type Entry = 0 | 10 | 11 | 20

const orders: ReadonlyArray<ReadonlyArray<Key>> = [[1], [2, 1], [1, 2, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]]

const names = ["", "a", "b", "c"]

let keys: ReadonlyArray<Key> = []
let entries: ReadonlyArray<Entry> = [0, 0, 0]
let index = 0

export const choose = (
  order: 0 | 1 | 2 | 3 | 4 | 5,
  first: Entry,
  second: Entry,
  third: Entry
) => {
  if (keys.length > 0 || entries.some((entry) => entry !== 0)) return
  keys = orders[order]
  entries = [first, second, third]
}

export const step = () => {
  if (index < keys.length) index++
}

/** The output for the first keys. */
const out = (): Record<string, number> => {
  const source: Record<string, number> = {}
  for (const key of keys.slice(0, index)) source[names[key]] = key
  const isDropped = (key: string) => entries[names.indexOf(key) - 1] === 0
  const evolver: Record<string, (key: string, value: number) => [string, number]> = {}
  for (const key of keys) {
    const entry = entries[key - 1]
    evolver[names[key]] = () => [names[Math.floor(entry / 10)], entry % 10]
  }
  return Struct.evolveEntries(Struct.omit(source, names.filter(isDropped)), evolver)
}

/** @refines ./Structs.tla */
export const refinesStructs = () => {
  const values = new Map<number, number>()
  for (const [name, value] of Object.entries(out())) values.set(names.indexOf(name), value)
  return {
    keys,
    entries: entries.map((entry) => entry === 0 ? [] : [Math.floor(entry / 10), entry % 10]),
    index,
    out: values
  }
}
