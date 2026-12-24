// @mutant TxQueue.ts :: if (currentSize < self.capacity) { => if (currentSize <= self.capacity) {
// @mutant TxQueue.ts :: yield* TxChunk.drop(self.items, 1) // Remove oldest item => yield* Effect.void
// @mutant TxQueue.ts :: return false // Drop the new item => return true
// @mutant Effect.ts :: if (!written) continue => if (true) continue
import * as Cause from "effect/Cause"
import * as Chunk from "effect/Chunk"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as TxQueue from "effect/TxQueue"
import { check, World } from "../../src/World.ts"

type Queue = TxQueue.TxQueue<number, "failed" | Cause.Done>
type Strategy = Queue["strategy"]

const world = new World()
let queue: Queue = world.sync(TxQueue.bounded<number, "failed" | Cause.Done>(1))
let strategy: Strategy | "none" = "none"
let accepted: Array<number> = []
let removed: Array<number> = []

/** A fiber, or what it returned: a finished fiber would keep apart states that behave the same. */
type Run<A> = Fiber.Fiber<A, "failed" | Cause.Done> | Exit.Exit<A, "failed" | Cause.Done>
const offers: Array<Run<boolean>> = []
const takes: Array<Run<ReadonlyArray<number>>> = []
let closer: "end" | "fail" | undefined = undefined
let isInterrupted = false

const getExit = <A>(run: Run<A>) => Exit.isExit(run) ? run : run.pollUnsafe()
const forget = <A>(runs: Array<Run<A>>) => {
  for (let i = 0; i < runs.length; i++) runs[i] = getExit(runs[i]) ?? runs[i]
}

const getItems = () => Chunk.toReadonlyArray(queue.items.ref.value)
const getState = () => queue.stateRef.value._tag

/** Runs one step, then records the messages that it put into the queue and those that it took out. */
const step = (run: () => void) => {
  const before = getItems()
  run()
  const after = getItems()
  accepted = accepted.concat(after.filter((message) => !before.includes(message)))
  removed = removed.concat(before.filter((message) => !after.includes(message)))
  forget(offers)
  forget(takes)
}

/** @fair */
export const choose = (chosen: Strategy) => {
  if (strategy !== "none") return
  strategy = chosen
  if (chosen === "unbounded") queue = world.sync(TxQueue.unbounded())
  if (chosen === "dropping") queue = world.sync(TxQueue.dropping(1))
  if (chosen === "sliding") queue = world.sync(TxQueue.sliding(1))
}

/** @fair */
export const offer = () => {
  if (strategy === "none" || offers.length === 2) return
  step(() => offers.push(world.fork(TxQueue.offer(queue, offers.length + 1))))
}

/** @fair */
export const take = () => {
  if (strategy === "none" || takes.length === 2) return
  step(() => {
    takes.push(world.fork(
      takes.length === 1 ? TxQueue.takeAll(queue) : Effect.map(TxQueue.take(queue), (message) => [message])
    ))
  })
}

/** `fail` doesn't look at the strategy, so one of them is enough for it. */
export const close = (how: "end" | "fail") => {
  if (how === "fail" && strategy !== "bounded") return
  if (strategy === "none" || closer !== undefined) return
  closer = how
  const wasOpen = getState() === "Open"
  step(() => {
    const exit = world.fork(
      how === "end" ? TxQueue.end(queue) : TxQueue.fail(queue, "failed")
    ).pollUnsafe()
    check(exit?._tag === "Success" && exit.value === wasOpen, "tells whether it closed the queue")
  })
}

export const interruptTake = () => {
  if (isInterrupted || takes.length === 0) return
  const [run] = takes
  if (Exit.isExit(run)) return
  isInterrupted = true
  step(() => run.interruptUnsafe())
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  if (index < world.tasks.length) step(() => world.runTask(index))
}

/** @refines ./TxQueueModel.tla */
export const refinesTxQueue = () => ({ strategy, items: getItems(), state: getState(), accepted, removed })

/** Only a closed queue, or a full one that drops, refuses a message. */
export const answersOffers = () => {
  for (let i = 0; i < offers.length; i++) {
    const message = i + 1
    const exit = getExit(offers[i])
    if (exit === undefined) check(!accepted.includes(message), "waits until it is accepted")
    else if (exit._tag === "Success") {
      check(exit.value === accepted.includes(message), "tells whether it is accepted")
      if (!exit.value) check(getState() !== "Open" || strategy === "dropping", "refuses for a reason")
    } else check(false, "never fails")
  }
}

/** Every message that left the queue went to one taker, unless the queue evicted it or was thrown away. */
export const deliversOnce = () => {
  const taken = takes.flatMap((run) => {
    const exit = getExit(run)
    return exit?._tag === "Success" ? exit.value : []
  })
  check(new Set(taken).size === taken.length, "delivers no message twice")
  check(taken.every((message) => removed.includes(message)), "delivers what left the queue")
  if (strategy !== "sliding" && closer !== "fail") {
    check(taken.length === removed.length, "loses no message")
  }
}

/** A taker fails with the reason why the queue is over. */
export const failsWithTheCause = () => {
  for (const run of takes) {
    const exit = getExit(run)
    if (exit?._tag !== "Failure" || (isInterrupted && run === takes[0])) continue
    check(getState() === "Done", "fails only once the queue is done")
    const [reason] = exit.cause.reasons
    check(
      reason._tag === "Fail" && (closer === "end" ? Cause.isDone(reason.error) : reason.error === "failed"),
      "the reason of the close"
    )
  }
}

/** Nobody waits beside a message, beside free room or for a queue that is over. @eventually */
export const settles = () =>
  strategy !== "none" && world.tasks.length === 0 && offers.length === 2 && takes.length === 2 &&
  takes.every((run) => getExit(run) !== undefined || (getState() === "Open" && getItems().length === 0)) &&
  offers.every((run) =>
    getExit(run) !== undefined || (strategy === "bounded" && getState() === "Open" && getItems().length === 1)
  )
