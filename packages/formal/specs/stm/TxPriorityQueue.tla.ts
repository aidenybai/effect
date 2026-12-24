// @mutant TxPriorityQueue.ts :: ord(arr[hi], value) <= 0 => ord(arr[hi], value) >= 0
// @mutant TxPriorityQueue.ts :: yield* TxRef.set(self.ref, C.drop(chunk, 1)) => yield* TxRef.set(self.ref, C.dropRight(chunk, 1))
// @mutant Effect.ts :: scheduleTask(pending, 0) => scheduleTask(() => {}, 0)
import * as Chunk from "effect/Chunk"
import type * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Option from "effect/Option"
import * as Order from "effect/Order"
import * as TxPriorityQueue from "effect/TxPriorityQueue"
import { check, World } from "../../src/World.ts"

const world = new World()
/** Even numbers come first. Which of two odd ones comes first isn't documented. */
const queue = world.sync(TxPriorityQueue.empty(Order.mapInput(Order.Number, (element: number) => element % 2)))
/** What the queue holds after each step: reading a chunk caches its array, which invariants mustn't do. */
let items: ReadonlyArray<number> = []

let offered: Array<number> = []
let taken: Array<number> = []
let removed: Array<number> = []
let last: Array<number> = []
let isRemoved = false
let isInterrupted = false

/** A fiber, or what it returned: a finished fiber would keep apart states that behave the same. */
type Run = Fiber.Fiber<number> | Exit.Exit<number>
let takes: Array<Run> = []
const getExit = (run: Run) => Exit.isExit(run) ? run : run.pollUnsafe()

const step = (run: () => void) => {
  run()
  items = Chunk.toReadonlyArray(queue.ref.value)
  for (const take of takes) {
    const exit = getExit(take)
    if (Exit.isExit(take) || exit?._tag !== "Success") continue
    taken = taken.concat(exit.value).sort()
    last = [exit.value]
  }
  takes = takes.map((take) => getExit(take) ?? take)
}

const insert = (elements: Array<number>, effect: Effect.Effect<void>) => {
  if (elements.some((element) => offered.includes(element))) return
  offered = offered.concat(elements).sort()
  last = []
  step(() => world.fork(effect))
}

/** Offers 1, then 2, which goes before it, then 3. */
export const offer = () => {
  const element = offered.length + 1
  if (element <= 3) insert([element], TxPriorityQueue.offer(queue, element))
}

export const offerAll = () => {
  insert([1, 2, 3], TxPriorityQueue.offerAll(queue, [3, 1, 2]))
}

/** @fair */
export const take = () => {
  if (takes.length < 2) step(() => takes.push(world.fork(TxPriorityQueue.take(queue))))
}

export const interruptTake = () => {
  const [run] = takes
  if (isInterrupted || run === undefined || Exit.isExit(run)) return
  isInterrupted = true
  step(() => run.interruptUnsafe())
}

export const takeOption = () => {
  if (items.length === 0 || takes.length < 2) return
  step(() => {
    const exit = world.fork(TxPriorityQueue.takeOption(queue)).pollUnsafe()
    check(exit?._tag === "Success" && Option.isSome(exit.value), "takes an element of a queue that isn't empty")
    if (exit?._tag !== "Success" || Option.isNone(exit.value)) return
    taken = taken.concat(exit.value.value).sort()
    last = [exit.value.value]
  })
}

export const removeIf = () => {
  if (isRemoved || isInterrupted) return
  isRemoved = true
  const isEven = (element: number) => element % 2 === 0
  removed = items.filter(isEven)
  step(() => world.fork(TxPriorityQueue.removeIf(queue, isEven)))
}

/** @fair */
export const run = (index: 0 | 1) => {
  if (index < world.tasks.length) step(() => world.runTask(index))
}

/** @refines ./TxPriorityQueueModel.tla */
export const refinesTxPriorityQueue = () => ({
  queue: new Set(items),
  offered: new Set(offered),
  taken: new Set(taken),
  removed: new Set(removed),
  last: new Set(last)
})

export const holdsNoElementTwice = () => new Set(items).size === items.length

/** No taker waits beside an element. @eventually */
export const settles = () =>
  world.tasks.length === 0 && takes.length === 2 &&
  takes.every((run) => getExit(run) !== undefined || items.length === 0)
