// @mutant Scheduler.ts :: buckets.splice(index, 0, [priority, [task]]) => buckets.push([priority, [task]])
// @mutant Scheduler.ts :: this.running ??= this.setImmediate(this.afterScheduled) => this.running ??= () => {}
import { MixedScheduler } from "effect/Scheduler"

let armed: Array<() => void> = []
let stamps = [0, 0, 0]
let rounds = [0, 0, 0]
let places = [0, 0, 0]
/** tla-ts starts with every choice of these. */
let priority1!: 0 | 1
let priority2!: 0 | 1
let priority3!: 0 | 1
let scheduled = 0
let ran = 0
let turn = 1

const set = (values: ReadonlyArray<number>, id: number, value: number) =>
  values.map((other, index) => index === id - 1 ? value : other)

/** Holds every callback of `setImmediate`, and takes it back when the dispatcher cancels it. */
const setImmediate = (callback: () => void) => {
  armed = [...armed, callback]
  return () => {
    armed = armed.filter((other) => other !== callback)
  }
}

const dispatcher = new MixedScheduler("async", setImmediate).makeDispatcher()

/** Schedules a task. Task 1 schedules `child` when it runs. */
const add = (id: number, child: 0 | 2 | 3) => {
  scheduled++
  stamps = set(stamps, id, scheduled)
  // A task of a running round belongs to the round after it.
  rounds = set(rounds, id, turn)
  dispatcher.scheduleTask(() => {
    ran++
    places = set(places, id, ran)
    turn = rounds[id - 1] + 1
    if (id === 1 && child !== 0 && stamps[child - 1] === 0) add(child, 0)
  }, [priority1, priority2, priority3][id - 1])
}

export const schedule = (id: 1 | 2 | 3, child: 0 | 2 | 3) => {
  if (stamps[id - 1] === 0 && (id === 1 || child === 0)) add(id, child)
}

/** The host runs the callback of `setImmediate`. @fair */
export const runImmediate = () => {
  const [callback] = armed
  if (callback === undefined) return
  armed = armed.slice(1)
  callback()
}

export const flush = () => {
  dispatcher.flush()
}

/** Never more than one callback waits. */
export const armsOnce = () => armed.length <= 1

const hasRun = () => places[0] !== 0

/** A task only runs once it is scheduled. */
export const runsScheduled = () => !hasRun() || isScheduled()

/** @leadsTo hasRun */
export const isScheduled = () => stamps[0] !== 0

const ids = [1, 2, 3]
const byId = (values: ReadonlyArray<number>) => new Map(ids.map((id) => [id, values[id - 1]]))

/** @refines ./Scheduler.tla */
export const refinesScheduler = () => ({
  priority: byId([priority1, priority2, priority3]),
  stamp: byId(stamps),
  round: byId(rounds),
  place: byId(places),
  next: scheduled,
  turn,
  isArmed: armed.length > 0
})
