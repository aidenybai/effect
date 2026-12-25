// @heap 10000
// @mutant reactivity/AtomRegistry.ts :: Math.ceil(idleTTL! / this.timeoutResolution) => Math.floor(idleTTL! / this.timeoutResolution)
// @mutant reactivity/AtomRegistry.ts :: nodes.delete(node) => nodes.has(node)
// @mutant reactivity/AtomRegistry.ts :: (timestamp % this.timeoutResolution) + this.timeoutResolution => (timestamp % this.timeoutResolution)
import * as Atom from "effect/reactivity/Atom"
import * as AtomRegistry from "effect/reactivity/AtomRegistry"

type Name = "short" | "long"

const names: ReadonlyArray<Name> = ["short", "long"]
const limit = 5

interface Timer {
  readonly at: number
  readonly run: () => void
}

let now = 0
let timers: Array<Timer> = []

Date.now = () => now
globalThis.setTimeout = ((run: () => void, millis: number) => {
  const timer = { at: now + millis, run }
  timers.push(timer)
  return timer
}) as any
globalThis.clearTimeout = ((timer: Timer) => {
  timers = timers.filter((other) => other !== timer)
}) as any

let tasks: Array<() => void> = []
const registry: any = AtomRegistry.make({
  timeoutResolution: 2,
  scheduleTask: (task) => {
    tasks.push(task)
    return () => {}
  }
})

// Atoms that don't read each other: the end of a derived atom takes its parents along too early, see
// repros/bugs/services-atom-idle-ttl-shared.ts. The resolution isn't 0 and no time is above 2^31, see
// repros/bugs/services-atom-idle-ttl-timer.ts.
const atoms: Record<Name, Atom.Writable<number>> = {
  short: Atom.setIdleTTL(Atom.make(0), 1),
  long: Atom.setIdleTTL(Atom.make(0), 3)
}

const close: Record<Name, (() => void) | undefined> = { short: undefined, long: undefined }
const since: Record<Name, number> = { short: 0, long: 0 }
const due: Record<Name, number> = { short: 0, long: 0 }

const getNode = (name: Name) => registry.nodes.get(atoms[name])
const getState = (name: Name) => getNode(name) === undefined ? "absent" : close[name] !== undefined ? "used" : "idle"

const runTasks = () => {
  while (tasks.length > 0) {
    const batch = tasks
    tasks = []
    for (const task of batch) task()
  }
}

export const use = (name: Name) => {
  if (close[name] !== undefined) return false
  close[name] = registry.mount(atoms[name])
  runTasks()
}

export const release = (name: Name) => {
  const unmount = close[name]
  if (unmount === undefined) return false
  close[name] = undefined
  unmount()
  runTasks()
  since[name] = now
  due[name] = registry.nodeTimeoutBucket.get(getNode(name))
}

export const pass = (step: 1 | 2) => {
  if (now + step > limit || timers.some((timer) => timer.at < now + step)) return false
  now += step
}

/** @fair */
export const fire = () => {
  let next: Timer | undefined
  for (const timer of timers) {
    if (next === undefined || timer.at < next.at) next = timer
  }
  if (next === undefined) return false
  timers = timers.filter((other) => other !== next)
  now = next.at
  next.run()
  runTasks()
}

/** @constraint */
export const isInTime = () => now <= limit

/** Every timer has an atom that waits for it, and every idle atom has a timer. */
export const noTimerIsLeft = () =>
  timers.every((timer) => names.some((name) => getState(name) === "idle" && due[name] === timer.at)) &&
  names.every((name) => getState(name) !== "idle" || timers.some((timer) => timer.at === due[name]))

/** @refines ./AtomIdleTimes.tla */
export const spec = () => ({
  now,
  state: { short: getState("short"), long: getState("long") },
  since: { short: since.short, long: since.long },
  due: { short: due.short, long: due.long }
})
