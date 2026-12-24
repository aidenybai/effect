// @mutant TxPubSub.ts :: [...subs, queue] => [queue]
// @mutant TxPubSub.ts :: yield* TxRef.set(self.shutdownRef, true) => yield* Effect.void
// @mutant TxPubSub.ts :: const accepted = yield* TxQueue.offer(queue, value) => const accepted = (yield* TxQueue.offer(queue, value)) || true
import * as Chunk from "effect/Chunk"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
import * as TxPubSub from "effect/TxPubSub"
import * as TxQueue from "effect/TxQueue"
import { check, World } from "../../src/World.ts"

type Strategy = TxPubSub.TxPubSub<number>["strategy"]

const world = new World()
let pubsub = world.sync(TxPubSub.bounded<number>(1))
let strategy: Strategy | "none" = "none"
let published: Array<number> = []
let isShutdown = false

/** A fiber, or what it returned: a finished fiber would keep apart states that behave the same. */
type Run<A> = Fiber.Fiber<A> | Exit.Exit<A>
const getExit = <A>(run: Run<A>) => Exit.isExit(run) ? run : run.pollUnsafe()

const publishes: Array<Run<boolean>> = []
/** Whether a subscriber that dropped the message was open and full when it was published. */
const isDropped = [false, false]

interface Subscriber {
  status: "new" | "open" | "closed"
  start: number
  gone: Array<number>
  scope: Scope.Closeable | undefined
  queue: TxQueue.TxQueue<number> | undefined
  taking: Run<number> | undefined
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

/** One subscriber is there from the start, and the other comes and leaves at any time. */
const isStarted = () => subscribers[1].status !== "new"

const getItems = (subscriber: Subscriber) =>
  subscriber.queue === undefined ? [] : Chunk.toReadonlyArray(subscriber.queue.items.ref.value)

/** Runs one step, then records the messages that it published and those that left a queue. */
const step = (run: () => void) => {
  const before = subscribers.map(getItems)
  run()
  for (let i = 0; i < 2; i++) {
    const after = getItems(subscribers[i])
    subscribers[i].gone = subscribers[i].gone.concat(before[i].filter((message) => !after.includes(message)))
    const { taking } = subscribers[i]
    if (taking !== undefined) subscribers[i].taking = getExit(taking) ?? taking
  }
  for (let i = 0; i < publishes.length; i++) {
    const exit = getExit(publishes[i])
    if (exit === undefined) continue
    publishes[i] = exit
    const message = i + 1
    const isAccepted = exit._tag === "Success" && (exit.value || isDropped[i])
    if (isAccepted && !published.includes(message)) published = published.concat(message)
  }
}

/** `TxSubscriptionRef.tla.ts` checks an unbounded one. @fair */
export const choose = (chosen: "bounded" | "dropping" | "sliding") => {
  if (strategy !== "none") return
  strategy = chosen
  if (chosen === "dropping") pubsub = world.sync(TxPubSub.dropping(1))
  if (chosen === "sliding") pubsub = world.sync(TxPubSub.sliding(1))
}

/** @fair */
export const publish = () => {
  if (!isStarted() || publishes.length === 2) return
  isDropped[publishes.length] = strategy === "dropping" && !isShutdown &&
    subscribers.some((subscriber) => subscriber.status === "open" && getItems(subscriber).length === 1)
  step(() => publishes.push(world.fork(TxPubSub.publish(pubsub, publishes.length + 1))))
}

const subscribe = (subscriber: Subscriber) => {
  const scope = Scope.makeUnsafe()
  step(() => {
    const exit = world.fork(Scope.provide(TxPubSub.subscribe(pubsub), scope)).pollUnsafe()
    if (exit?._tag === "Success") subscriber.queue = exit.value
  })
  subscriber.scope = scope
  subscriber.status = "open"
  subscriber.start = published.length
}

/** @fair */
export const start = () => {
  if (strategy !== "none" && !isStarted()) subscribe(subscribers[1])
}

export const join = () => {
  if (isStarted() && subscribers[0].status === "new") subscribe(subscribers[0])
}

export const take = () => {
  const { queue, taking } = subscribers[1]
  if (queue === undefined || taking !== undefined) return
  step(() => {
    subscribers[1].taking = world.fork(TxQueue.take(queue))
  })
}

/** A publisher that waits for room at one subscriber gave its message to nobody. */
export const interruptPublish = () => {
  const publish = publishes.at(-1)
  if (publish !== undefined && !Exit.isExit(publish)) step(() => publish.interruptUnsafe())
}

/** Closing the scope of a subscription ends it. */
export const leave = () => {
  const [subscriber] = subscribers
  if (subscriber.scope === undefined || isShutdown) return
  step(() => world.fork(Scope.close(subscriber.scope!, Exit.void)))
  subscriber.scope = undefined
  subscriber.status = "closed"
}

export const shutdown = () => {
  if (!isStarted() || isShutdown) return
  isShutdown = true
  step(() => world.fork(TxPubSub.shutdown(pubsub)))
  for (const subscriber of subscribers) if (subscriber.status === "open") subscriber.status = "closed"
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  if (index < world.tasks.length) step(() => world.runTask(index))
}

/** @refines ./TxPubSubModel.tla */
export const refinesTxPubSub = () => {
  const [a, b] = subscribers
  return {
    strategy,
    published,
    start: { 0: a.start, 1: b.start },
    gone: { 0: a.gone, 1: b.gone },
    queue: { 0: getItems(a), 1: getItems(b) },
    status: { 0: a.status, 1: b.status },
    isShutdown
  }
}

/** Only a pubsub that is shut down, or a full subscriber that drops, refuses a message. */
export const answersPublishers = () => {
  for (let i = 0; i < publishes.length; i++) {
    const exit = getExit(publishes[i])
    if (exit === undefined) check(strategy === "bounded", "only a bounded pubsub makes a publisher wait")
    else if (exit._tag === "Failure") check(Exit.hasInterrupts(exit) && !published.includes(i + 1), "publishes nothing")
    else if (!exit.value) check(isDropped[i] || isShutdown, "refuses for a reason")
    else check(!isDropped[i], "tells that a subscriber missed the message")
  }
}

/** Only open subscriptions are kept. */
export const forgetsSubscribers = () => {
  const open = subscribers.filter((subscriber) => subscriber.scope !== undefined).map((subscriber) => subscriber.queue)
  check(pubsub.subscribersRef.value.length === open.length, "keeps the open subscriptions")
  check(open.every((queue) => pubsub.subscribersRef.value.includes(queue!)), "keeps no other")
}

/** No publisher waits while every subscriber has room, and no taker waits beside a message. @eventually */
export const settles = () =>
  strategy !== "none" && world.tasks.length === 0 && publishes.length === 2 &&
  publishes.every((run) => getExit(run) !== undefined || subscribers.some((other) => getItems(other).length === 1)) &&
  subscribers.every(({ queue, taking }) =>
    taking === undefined || getExit(taking) !== undefined ||
    (queue!.stateRef.value._tag === "Open" && queue!.items.ref.value.length === 0)
  )
