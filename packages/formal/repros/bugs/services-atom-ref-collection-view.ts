// The docs of Vue's `useAtomRef` say that it "Returns a read-only Vue ref that tracks an atom reference", and a
// collection "notifies subscribers when items are inserted, removed, or changed".
// `AtomRef.collection` changes its array in place, so listeners get the array they already have. `useAtomRef` of
// @effect/atom-vue and @effect/atom-solid compare the new value with the old one, see the same array, and never
// render the items that `push`, `insertAt` and `remove` changed. The same goes for `collection.map((refs) => refs)`.
// @effect/atom-react renders on every notification, and isn't affected. Solid needs `node --conditions=browser` to
// render at all, so it isn't part of this file.
import * as AtomRef from "effect/reactivity/AtomRef"
import { createRequire } from "node:module"

// This package doesn't depend on the one for Vue.
const root = new URL("../../../atom/vue/src/index.ts", import.meta.url)
const atom = await import(root.href)
const vue = await import(createRequire(root).resolve("vue"))

const results: Array<boolean> = []
const report = (name: string, seen: ReadonlyArray<number>) => {
  const isUpdated = seen[seen.length - 1] === 2
  console.log(`${name} rendered`, seen, isUpdated ? "ok" : "the list has 2 items")
  results.push(isUpdated)
}

{
  const todos = AtomRef.collection(["first"])
  const seen: Array<number> = []
  vue.effectScope().run(() => {
    const items = atom.useAtomRef(() => todos)
    vue.watchEffect(() => seen.push(items.value.length))
  })
  todos.push("second")
  await vue.nextTick()
  report("Vue", seen)
}

{
  const todos = AtomRef.collection(["first"])
  const seen: Array<number> = [1]
  todos.map((refs) => refs).subscribe((refs) => seen.push(refs.length))
  todos.push("second")
  report("A mapped ref", seen)
}

process.exit(results.every((result) => result) ? 0 : 1)
