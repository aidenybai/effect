/**
 * `Atom.batch` promises that "dependent updates observe the final batched state", and the test
 * "read correct updated state in batch" reads a derived atom inside a batch and gets the new value.
 * That holds for an atom that reads the written atom itself. An atom two steps away still returns
 * its old value inside the batch, and an atom that reads both a near and a far one runs on a mix of
 * new and old values during the commit. `invalidate` marks only the direct dependents of a
 * change as stale while a batch collects.
 */
import * as Atom from "effect/reactivity/Atom"
import * as AtomRegistry from "effect/reactivity/AtomRegistry"

const registry = AtomRegistry.make()
const count = Atom.make(0)
const doubled = Atom.map(count, (value) => value * 2)
const label = Atom.map(doubled, (value) => `doubled: ${value}`)

registry.mount(label)

let inside = ""
Atom.batch(() => {
  registry.set(count, 1)
  inside = registry.get(label)
})
console.log(`inside the batch: "${inside}", expected "doubled: 2"`)

const runs: Array<string> = []
const next = Atom.map(count, (value) => value)
const far = Atom.map(Atom.map(Atom.map(count, (value) => value), (value) => value), (value) => value)
const pair = Atom.make((get) => {
  runs.push(`${get(next)},${get(far)}`)
})
registry.mount(pair)
runs.length = 0
Atom.batch(() => registry.set(count, 2))
console.log(`runs of an atom that reads \`count\` in two ways: ${runs.join(" ")}, expected 2,2`)

registry.dispose()
process.exitCode = inside === "doubled: 2" && runs.join(" ") === "2,2" ? 0 : 1
