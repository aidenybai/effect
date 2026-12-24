// @mutant TxSubscriptionRef.ts :: yield* TxQueue.offer(sub, current) => yield* Effect.void
// @mutant TxSubscriptionRef.ts :: yield* TxPubSub.publish(self.pubsub, newValue) => yield* TxPubSub.publish(self.pubsub, current)
// @mutant TxPubSub.ts :: q !== queue)) => q === queue))
import * as Chunk from "effect/Chunk"
import type * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
import * as TxQueue from "effect/TxQueue"
import * as TxSubscriptionRef from "effect/TxSubscriptionRef"
import { check, World } from "../../src/World.ts"

const world = new World()
const ref = world.sync(TxSubscriptionRef.make(0))
let published = [0]

interface Subscriber {
  status: "new" | "open" | "closed"
  start: number
  gone: Array<number>
  scope: Scope.Closeable | undefined
  queue: TxQueue.TxQueue<number> | undefined
  /** A fiber, or what it returned: a finished fiber would keep apart states that behave the same. */
  taking: Fiber.Fiber<number> | Exit.Exit<number> | undefined
}
const makeSubscriber = (): Subscriber => ({
  status: "new",
  start: 0,
  gone: [],
  scope: undefined,
  queue: undefined,
  taking: undefined
})
const subscribers = [makeSubscriber(), makeSubscriber()]

const getExit = <A>(run: Fiber.Fiber<A> | Exit.Exit<A>) => Exit.isExit(run) ? run : run.pollUnsafe()
const getItems = (subscriber: Subscriber) =>
  subscriber.queue === undefined ? [] : Chunk.toReadonlyArray(subscriber.queue.items.ref.value)

/** Runs one step, then records the messages that left a queue. */
const step = (run: () => void) => {
  const before = subscribers.map(getItems)
  run()
  for (let i = 0; i < 2; i++) {
    const { gone, taking } = subscribers[i]
    const left = getItems(subscribers[i])
    subscribers[i].gone = gone.concat(before[i].slice(0, Math.max(0, before[i].length - left.length)))
    if (taking !== undefined) subscribers[i].taking = getExit(taking) ?? taking
  }
}

/** One subscriber is there from the start and takes on and on. The other comes and leaves, and takes once. */
const isStarted = () => subscribers[1].status !== "new"

/** @fair */
export const write = () => {
  const value = published.length
  if (!isStarted() || value === 3) return
  const effect: Effect.Effect<number | void> = value === 1
    ? TxSubscriptionRef.set(ref, value)
    : TxSubscriptionRef.getAndUpdate(ref, (current) => current + 1)
  // The new value reaches the queues in this step, before any taker wakes.
  const before = subscribers.map(getItems)
  const exit = world.fork(effect).pollUnsafe()
  check(exit?._tag === "Success" && exit.value === (value === 1 ? undefined : 1), "returns the previous value")
  published = published.concat(value)
  for (let i = 0; i < 2; i++) {
    const isOpen = subscribers[i].status === "open"
    check(getItems(subscribers[i]).length === before[i].length + (isOpen ? 1 : 0), "reaches the open subscribers")
  }
}

const subscribe = (subscriber: Subscriber) => {
  const scope = Scope.makeUnsafe()
  step(() => {
    const exit = world.fork(Scope.provide(TxSubscriptionRef.changes(ref), scope)).pollUnsafe()
    if (exit?._tag === "Success") subscriber.queue = exit.value
  })
  subscriber.scope = scope
  subscriber.status = "open"
  subscriber.start = published.length - 1
}

/** @fair */
export const start = () => {
  if (!isStarted()) subscribe(subscribers[1])
}

export const join = () => {
  if (isStarted() && subscribers[0].status === "new") subscribe(subscribers[0])
}

/** @fair */
export const take = (index: 0 | 1) => {
  const { queue, scope, taking } = subscribers[index]
  if (queue === undefined || scope === undefined) return
  if (taking !== undefined && (index === 0 || !Exit.isExit(taking))) return
  step(() => {
    subscribers[index].taking = world.fork(TxQueue.take(queue))
  })
}

/** Closing the scope of a subscription ends it. */
export const leave = () => {
  const [subscriber] = subscribers
  if (subscriber.scope === undefined) return
  step(() => world.fork(Scope.close(subscriber.scope!, Exit.void)))
  subscriber.scope = undefined
  subscriber.status = "closed"
}

/** @fair */
export const run = (index: 0 | 1) => {
  if (index < world.tasks.length) step(() => world.runTask(index))
}

/** @refines ./TxSubscriptionRef.tla */
export const refinesTxSubscriptionRef = () => {
  const [a, b] = subscribers
  return {
    value: ref.ref.value,
    published,
    start: { 0: a.start, 1: b.start },
    gone: { 0: a.gone, 1: b.gone },
    queue: { 0: getItems(a), 1: getItems(b) },
    status: { 0: a.status, 1: b.status }
  }
}

export const forgetsSubscribers = () => {
  const open = subscribers.filter(({ status }) => status === "open").length
  check(ref.pubsub.subscribersRef.value.length === open, "keeps only the open subscriptions")
}

/** A subscriber that keeps taking gets every value. @eventually */
export const reachesSubscriber = () => published.length === 3 && subscribers[1].gone.length === 3
