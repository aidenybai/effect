// @mutant TxQueue.ts :: if (isDoneCause(state.cause)) { => if (false) {
// @mutant TxQueue.ts :: const toTake = Math.min(currentSize, maximum) => const toTake = minimum
// @mutant TxQueue.ts :: const shouldWaitForFull = requestedCount <= self.capacity => const shouldWaitForFull = true
// @mutant TxQueue.ts :: currentSize >= self.capacity) => currentSize > self.capacity)
import * as Cause from "effect/Cause"
import * as Chunk from "effect/Chunk"
import * as Effect from "effect/Effect"
import * as MutableList from "effect/MutableList"
import * as Option from "effect/Option"
import * as Queue from "effect/Queue"
import * as TxQueue from "effect/TxQueue"
import { check, World } from "../../src/World.ts"

type Strategy = "bounded" | "unbounded" | "dropping" | "sliding"
type Failure = "failed" | Cause.Done

const capacity = 2
const world = new World()
const makers = {
  bounded: () => ({
    plain: world.sync(Queue.bounded<number, Failure>(capacity)),
    tx: world.sync(TxQueue.bounded<number, Failure>(capacity))
  }),
  unbounded: () => ({
    plain: world.sync(Queue.unbounded<number, Failure>()),
    tx: world.sync(TxQueue.unbounded<number, Failure>())
  }),
  dropping: () => ({
    plain: world.sync(Queue.dropping<number, Failure>(capacity)),
    tx: world.sync(TxQueue.dropping<number, Failure>(capacity))
  }),
  sliding: () => ({
    plain: world.sync(Queue.sliding<number, Failure>(capacity)),
    tx: world.sync(TxQueue.sliding<number, Failure>(capacity))
  })
}

let queues: ReturnType<typeof makers["bounded"]> | undefined = undefined
let nextMessage = 0

/** What an effect does right now: it returns, fails or waits. One that waits is interrupted, and changes nothing. */
const observe = (effect: Effect.Effect<unknown, unknown>): string => {
  const fiber = world.fork(effect)
  const exit = fiber.pollUnsafe()
  if (exit === undefined) {
    fiber.interruptUnsafe()
    world.runBatch()
    return "waits"
  }
  if (exit._tag === "Success") return JSON.stringify(exit.value)
  // The interruption of a shutdown names a fiber in one of them only.
  return exit.cause.reasons.map((reason) => reason._tag === "Fail" ? JSON.stringify(reason.error) : reason._tag).join()
}

const both = (
  plain: (queue: Queue.Queue<number, Failure>) => Effect.Effect<unknown, unknown>,
  tx: (queue: TxQueue.TxQueue<number, Failure>) => Effect.Effect<unknown, unknown>
) => {
  if (queues === undefined) return
  const [expected, found] = [observe(plain(queues.plain)), observe(tx(queues.tx))]
  check(expected === found, `Queue: ${expected}, TxQueue: ${found}`)
}

export const make = (strategy: Strategy) => {
  queues ??= makers[strategy]()
}

export const offer = () => {
  if (nextMessage === 4 || queues === undefined) return
  const message = nextMessage++
  both((queue) => Queue.offer(queue, message), (queue) => TxQueue.offer(queue, message))
}

type Answers<Q> = { readonly [question: string]: (queue: Q) => Effect.Effect<unknown, unknown> }

const plainAnswers = {
  take: Queue.take,
  takeAll: Queue.takeAll,
  poll: (queue) => Effect.map(Queue.poll(queue), Option.toArray),
  peek: Queue.peek,
  clear: Queue.clear,
  size: Queue.size,
  isFull: Queue.isFull
} satisfies Answers<Queue.Queue<number, Failure>>

const txAnswers = {
  take: TxQueue.take,
  takeAll: TxQueue.takeAll,
  poll: (queue) => Effect.map(TxQueue.poll(queue), Option.toArray),
  peek: TxQueue.peek,
  clear: TxQueue.clear,
  size: TxQueue.size,
  isFull: TxQueue.isFull
} satisfies Answers<TxQueue.TxQueue<number, Failure>>

export const ask = (question: "take" | "takeAll" | "poll" | "peek" | "clear" | "size" | "isFull") => {
  both(plainAnswers[question], txAnswers[question])
}

export const takeN = (n: -1 | 0 | 1 | 2 | 3) => {
  both((queue) => Queue.takeN(queue, n), (queue) => TxQueue.takeN(queue, n))
}

/** `TxQueue` documents that `min > max` returns nothing, where `Queue` waits for `min`. */
export const takeBetween = (min: 0 | 1 | 2, max: 0 | 1 | 2 | 3) => {
  if (min > max) return
  both((queue) => Queue.takeBetween(queue, min, max), (queue) => TxQueue.takeBetween(queue, min, max))
}

/** `TxQueue.fail` documents that it discards the messages, which `Queue.fail` keeps, so this uses `failCause`. */
export const close = (how: "end" | "failCause") => {
  both(
    (queue) => how === "end" ? Queue.end(queue) : Queue.failCause(queue, Cause.fail("failed")),
    (queue) => how === "end" ? TxQueue.end(queue) : TxQueue.failCause(queue, Cause.fail("failed"))
  )
}

export const sameSizes = () => {
  if (queues === undefined) return
  const { plain, tx } = queues
  check(Queue.sizeUnsafe(plain) === tx.items.ref.value.length, "same size")
  check(plain.state._tag === tx.stateRef.value._tag, "same state")
  check(world.idle && tx.items.ref.pending.size === 0, "nobody waits")
}

/** The ids of fibers and the versions of refs only grow. No fiber waits, so nothing compares them again. @view */
export const contents = () => ({
  strategy: queues?.tx.strategy,
  nextMessage,
  plain: queues && [queues.plain.state._tag, ...MutableList.toArray(queues.plain.messages)],
  tx: queues && [queues.tx.stateRef.value._tag, ...Chunk.toReadonlyArray(queues.tx.items.ref.value)]
})
