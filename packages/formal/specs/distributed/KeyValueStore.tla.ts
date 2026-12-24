// @heap 10000
// @mutant persistence/KeyValueStore.ts :: clear: self.clearPrefix(prefix) => clear: self.clear
// @mutant persistence/KeyValueStore.ts :: key.startsWith(prefix) ? [key.slice(prefix.length)] : [] => [key]
import * as Effect from "effect/Effect"
import * as KeyValueStore from "effect/persistence/KeyValueStore"
import { check, World } from "../../src/World.ts"

// The in-memory store and a view of it with a prefix, compared with a plain list of entries after every operation.

const world = new World()
const store = world.sync(Effect.provide(KeyValueStore.KeyValueStore, KeyValueStore.layerMemory))
const view = KeyValueStore.prefix(store, "p")
let model: ReadonlyArray<readonly [key: string, value: string]> = []
let operations = 0

type Key = "a" | "pa"

const compare = () => {
  for (const key of ["a", "p", "pa", "ppa"]) {
    const value = model.find((entry) => entry[0] === key)?.[1]
    check(world.sync(store.get(key)) === value, "get")
    check(world.sync(store.has(key)) === (value !== undefined), "has")
    check(world.sync(view.get(key)) === model.find((entry) => entry[0] === "p" + key)?.[1], "get of the view")
  }
  const keys = model.map((entry) => entry[0]).sort().join()
  const viewed = model.filter((entry) => entry[0].startsWith("p")).map((entry) => entry[0].slice(1))
  check([...world.sync(store.keys)].sort().join() === keys, "keys")
  check(world.sync(store.size) === model.length && world.sync(store.isEmpty) === (model.length === 0), "size")
  check([...world.sync(view.keys)].sort().join() === viewed.sort().join(), "keys of the view")
  check(world.sync(view.size) === viewed.length, "size of the view")
}

const isDone = () => operations === 3 || ++operations > 3

const put = (key: string, value: string) => {
  model = [...model.filter((entry) => entry[0] !== key), [key, value]]
}

export const set = (isView: boolean, key: Key) => {
  if (isDone()) return
  world.sync((isView ? view : store).set(key, "x"))
  put((isView ? "p" : "") + key, "x")
  compare()
}

export const remove = (isView: boolean, key: Key) => {
  if (isDone()) return
  world.sync((isView ? view : store).remove(key))
  model = model.filter((entry) => entry[0] !== (isView ? "p" : "") + key)
  compare()
}

export const modify = (isView: boolean, key: Key) => {
  if (isDone()) return
  const full = (isView ? "p" : "") + key
  const before = model.find((entry) => entry[0] === full)?.[1]
  const after = world.sync((isView ? view : store).modify(key, (value) => value + "!"))
  check(after === (before === undefined ? undefined : before + "!"), "modify returns the new value")
  if (after !== undefined) put(full, after)
  compare()
}

export const clear = (isView: boolean) => {
  if (isDone()) return
  world.sync((isView ? view : store).clear)
  model = isView ? model.filter((entry) => !entry[0].startsWith("p")) : []
  compare()
}

export const clearPrefix = (isView: boolean, key: "" | "a" | "p") => {
  if (isDone()) return
  world.sync((isView ? view : store).clearPrefix(key))
  model = model.filter((entry) => !entry[0].startsWith((isView ? "p" : "") + key))
  compare()
}
