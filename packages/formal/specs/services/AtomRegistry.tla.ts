// @heap 10000
// @mutant reactivity/AtomRegistry.ts :: if (initialized && this.atom.equals(this._value, value)) { => if (false) {
// @mutant reactivity/AtomRegistry.ts :: if (this.state === NodeState.valid) return true => if (this.state === NodeState.valid) return this.isObserved
// @mutant reactivity/AtomRegistry.ts :: batchRebuildNode(stale[i]) => stale[i]
import * as Atom from "effect/reactivity/Atom"
import * as AtomRegistry from "effect/reactivity/AtomRegistry"
import { check } from "../../src/World.ts"

type Name = "a" | "b" | "sum" | "top"

const names: ReadonlyArray<Name> = ["a", "b", "sum", "top"]

let tasks: Array<() => void> = []
let unsubscribe: (() => void) | undefined
/** The derived atoms that ran and the values that the listener heard, during the current action. */
let runs: Array<Name> = []
let heard: Array<number> = []

const registry = AtomRegistry.make({
  scheduleTask: (task) => {
    tasks.push(task)
    return () => {}
  }
})

const a = Atom.make(0)
const b = Atom.make(0)
const sum = Atom.make((get): number => {
  runs.push("sum")
  return (get(a) + get(b)) % 3
})
const top = Atom.make((get): number => {
  runs.push("top")
  return (get(a) + 2 * get(sum)) % 3
})
const atoms: Record<Name, Atom.Atom<number>> = { a, b, sum, top }

const getNode = (name: Name): any => registry.getNodes().get(atoms[name])
const isValid = (name: Name) => getNode(name) !== undefined && getNode(name).currentState() === "valid"
const getValue = (name: Name): number | undefined => isValid(name) ? getNode(name)._value : undefined
const getPending = (): number => (registry as any).dispatcher.buckets[0]?.[1].length ?? 0
const count = (name: Name) => runs.filter((other) => other === name).length

/** Runs one public call, and checks what the listener heard and which atoms ran. */
const act = (isBatch: boolean, call: () => void) => {
  const wasListening = unsubscribe !== undefined
  const before = names.map(getValue)
  call()
  const after = names.map(getValue)
  if (wasListening) {
    check(
      heard.length === 0 ? after[3] === before[3] : heard[heard.length - 1] === after[3],
      "a listener missed the value"
    )
  }
  const isChanged = before[0] !== after[0] || before[1] !== after[1]
  check(isChanged || before[2] === undefined || count("sum") === 0, "sum ran without a change")
  check(isChanged || before[3] === undefined || count("top") === 0, "top ran without a change")
  if (isBatch) {
    check(heard.length <= 1, "a listener heard a value from the middle of a batch")
    check(count("sum") <= 1 && count("top") <= 1, "an atom ran twice in a batch")
    if (wasListening) {
      check(heard.length === 0 || after[3] !== before[3], "a listener heard an equal value")
    }
  }
  runs = []
  heard = []
}

const flip = (atom: Atom.Writable<number>) => registry.set(atom, 1 - registry.get(atom))

export const write = (source: "a" | "b") => {
  act(false, () => flip(source === "a" ? a : b))
}

/** Writes the value that `a` has already. */
export const rewrite = () => {
  act(false, () => registry.set(a, registry.get(a)))
}

/**
 * An atom that reads the written one is current inside the batch too.
 * `repros/bugs/services-atom-batch-stale-read.ts`: one that is two steps away isn't, so this reads
 * `sum` and not `top`.
 */
export const writeBoth = (isRead: boolean) => {
  if (isRead) {
    Atom.batch(() => {
      flip(b)
      registry.get(sum)
      flip(a)
      check(registry.get(sum) === (registry.get(a) + registry.get(b)) % 3, "a read in a batch is old")
    })
    runs = []
    heard = []
  } else {
    act(true, () =>
      Atom.batch(() => {
        flip(a)
        flip(b)
      }))
  }
}

export const read = (name: "sum" | "top") => {
  act(false, () => registry.get(atoms[name]))
}

export const subscribe = () => {
  if (unsubscribe !== undefined) return
  act(false, () => {
    unsubscribe = registry.subscribe(top, (value) => {
      heard.push(value)
    })
  })
}

export const release = () => {
  // Each release queues one more removal, so the search needs a bound.
  if (unsubscribe === undefined || getPending() > 1) return
  unsubscribe()
  unsubscribe = undefined
}

/** @fair */
export const runTasks = () => {
  if (tasks.length === 0) return
  const batch = tasks
  tasks = []
  act(false, () => {
    for (const task of batch) task()
  })
}

/** An atom that something listens to is never left stale. */
export const observedIsCurrent = () => unsubscribe === undefined || isValid("top")

export const linksGoBothWays = () =>
  names.every((name) => {
    const node = getNode(name)
    return node === undefined || (
      [...node.parents].every((parent: any) =>
        parent.children.has(node) && registry.getNodes().get(parent.atom) === parent
      ) &&
      [...node.children].every((child: any) => child.parents.has(node))
    )
  })

/** Once the scheduled removals ran, an atom has a node only while something uses it. */
export const leaksNoNode = () => tasks.length > 0 || unsubscribe !== undefined || registry.getNodes().size === 0

/** @refines ./AtomRegistryDiamond.tla */
export const refinesAtomRegistry = () => ({
  value: Object.fromEntries(names.filter(isValid).map((name) => [name, getNode(name)._value as number]))
})
