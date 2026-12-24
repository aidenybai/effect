// @mutant Effect.ts :: if (mutable.retry || !isTransactionConsistent(mutable)) { => if (mutable.retry) {
// @mutant Effect.ts :: if (!isTransactionConsistent(state)) { => if (false) {
// @mutant Effect.ts :: ref.version = ref.version + 1 => ref.version = ref.version
// @mutant Effect.ts :: if (!written) continue => if (written) continue
// @mutant Effect.ts :: ref.pending.set(key, onCall) => ref.pending
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as TxRef from "effect/TxRef"
import { World } from "../../src/World.ts"

type Id = 0 | 1
type Name = 0 | 1
type Phase = "idle" | "running" | "waiting" | "woken" | "committed" | "failed" | "interrupted"

interface Entry {
  readonly held: boolean
  readonly version: number
  readonly seen: number
  readonly value: number
  readonly written: boolean
}
type Entries = Record<Name, Entry>

const ids = [0, 1] as const
const world = new World()
const x = 0
const y = 1
const refs = [TxRef.makeUnsafe(0), TxRef.makeUnsafe(0)] as const
const absent: Entry = { held: false, version: 0, seen: 0, value: 0, written: false }

const fibers: Array<Fiber.Fiber<void, string> | undefined> = [undefined, undefined]
/** The state that the engine keeps for the transaction of each fiber. */
const states: Array<(Effect.Transaction["Service"] & { readonly retry?: boolean }) | undefined> = [undefined, undefined]
/** The value that each body found when it first touched a ref. */
const seen: Array<Record<Name, number>> = [{ 0: 0, 1: 0 }, { 0: 0, 1: 0 }]
/** The key under which each sleeping fiber is in `pending` of the refs that it touched. */
const keys: Array<unknown> = [undefined, undefined]
let log: Array<Entries> = []
let trace: Array<Record<Name, number>> = [{ 0: 0, 1: 0 }]
let interrupts = 0

const observe = (id: Id, name: Name, found: number) => {
  if (!states[id]!.journal.get(refs[name])?.written) seen[id] = { ...seen[id], [name]: found }
  return found
}
const read = (id: Id, name: Name) =>
  TxRef.get(refs[name]).pipe(
    Effect.map((value) => observe(id, name, value)),
    Effect.tap(() => Effect.yieldNow)
  )
const write = (id: Id, name: Name, value: number) =>
  TxRef.modify(refs[name], (found) => [observe(id, name, found), value]).pipe(
    Effect.andThen(Effect.yieldNow)
  )
const start = Effect.fnUntraced(function*(id: Id) {
  states[id] = yield* Effect.Transaction
  yield* Effect.yieldNow
})

/**
 * Each body yields between its operations, so that others can run there. The first two together have a write skew:
 * each reads what the other writes.
 */
const bodies = {
  copiesX: Effect.fnUntraced(function*(id: Id) {
    yield* start(id)
    yield* write(id, y, (yield* read(id, x)) + 1)
  }),
  copiesY: Effect.fnUntraced(function*(id: Id) {
    yield* start(id)
    const found = yield* read(id, y)
    yield* write(id, x, found + 1)
    if (found === 0) return yield* Effect.fail("y is 0")
  }),
  waitsForY: Effect.fnUntraced(function*(id: Id) {
    yield* start(id)
    if ((yield* read(id, y)) === 0) return yield* Effect.txRetry
    yield* write(id, x, 2)
  })
}

const getPhase = (id: Id): Phase => {
  const fiber = fibers[id]
  if (fiber === undefined) return "idle"
  const exit = fiber.pollUnsafe()
  if (exit === undefined) {
    if (!states[id]?.retry) return "running"
    return refs.every((ref) => !states[id]!.journal.has(ref) || ref.pending.has(keys[id])) ? "waiting" : "woken"
  }
  if (exit._tag === "Success") return "committed"
  return exit.cause.reasons.some((reason) => reason._tag === "Fail") ? "failed" : "interrupted"
}

const getEntries = (id: Id): Entries => {
  const toEntry = (name: Name): Entry => {
    const entry = states[id]?.journal.get(refs[name])
    return entry === undefined
      ? absent
      : { held: true, version: entry.version, seen: seen[id][name], value: entry.value, written: entry.written }
  }
  return { 0: toEntry(0), 1: toEntry(1) }
}

/** Runs one step, then records the commit and the new sleeper that it made. */
const step = (run: () => void) => {
  const before = ids.map((id) => ({ phase: getPhase(id), entries: getEntries(id) }))
  run()
  for (const id of ids) {
    if (before[id].phase !== "committed" && getPhase(id) === "committed") {
      log = log.concat([before[id].entries])
      trace = trace.concat([{ 0: refs[0].value, 1: refs[1].value }])
    }
    if (fibers[id]?.pollUnsafe() !== undefined || !states[id]?.retry) keys[id] = undefined
    else if (keys[id] === undefined) {
      keys[id] = refs.flatMap((ref) => [...ref.pending.keys()]).find((key) => !keys.includes(key))
    }
  }
}

/** @fair */
export const fork = (id: Id, body: keyof typeof bodies) => {
  if (fibers[id] !== undefined) return
  step(() => {
    fibers[id] = world.fork(Effect.tx(bodies[body](id)))
  })
}

export const interrupt = (id: Id) => {
  if (interrupts > 0 || fibers[id] === undefined || fibers[id].pollUnsafe() !== undefined) return
  interrupts++
  step(() => fibers[id]!.interruptUnsafe())
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  if (index < world.tasks.length) step(() => world.runTask(index))
}

const getWaiters = (name: Name) => new Set(ids.filter((id) => refs[name].pending.has(keys[id])))

/** @refines ./Transaction.tla Spec */
export const refinesTransaction = () => ({
  store: { 0: refs[0].value, 1: refs[1].value },
  version: { 0: refs[0].version, 1: refs[1].version },
  phase: { 0: getPhase(0), 1: getPhase(1) },
  journal: { 0: getEntries(0), 1: getEntries(1) },
  pending: { 0: getWaiters(0), 1: getWaiters(1) },
  log,
  trace
})

/** Every sleeper is known, and the ref that it waits for still has the value that made it sleep. */
export const sleepsWhileYIs0 = () =>
  ids.every((id) => getPhase(id) !== "waiting" || refs[y].value === 0) &&
  refs.every((ref) => [...ref.pending.keys()].every((key) => keys.includes(key)))

/** @eventually */
export const settles = () => ids.every((id) => !["idle", "running", "woken"].includes(getPhase(id)))
