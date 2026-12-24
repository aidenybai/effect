// Two subscribers and two updates in any order, where the newest subscriber can
// be interrupted. The second one yields after each value, so it falls behind.
// @mutant SubscriptionRef.ts :: PubSub.unbounded<A>({ replay: 1 }) => PubSub.unbounded<A>({ replay: 2 })
// @mutant SubscriptionRef.ts :: self.semaphore = Semaphore.makeUnsafe(1) => self.semaphore = Semaphore.makeUnsafe(2)
// @mutant SubscriptionRef.ts :: const setUnsafe = <A>(self: SubscriptionRef<A>, value: A) => const setUnsafe = <A>(self: SubscriptionRef<A>, value: A, _ = PubSub.publishUnsafe(self.pubsub, value))
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Stream from "effect/Stream"
import * as SubscriptionRef from "effect/SubscriptionRef"
import { World } from "../../src/World.ts"

interface Subscriber {
  readonly from: number
  readonly fiber: Fiber.Fiber<void>
}

const world = new World()
const ref = world.sync(SubscriptionRef.make(0))
let updates: Array<Fiber.Fiber<unknown>> = []
let subscribers: Array<Subscriber> = []
let seen: Array<ReadonlyArray<number>> = [[], []]
let arrived = 0
let finished = 0
let interrupts = 0

const settle = () => {
  updates = updates.filter((fiber) => fiber.pollUnsafe() === undefined)
}

const start = (update: Effect.Effect<unknown>) => {
  if (arrived === 2) return
  arrived++
  updates = [...updates, world.fork(update)]
  settle()
}

const finish = <A, E>(update: Effect.Effect<A, E>) =>
  Effect.tap(update, () =>
    Effect.sync(() => {
      finished++
    }))

export const update = () => start(finish(SubscriptionRef.update(ref, (value) => value + 1)))

export const updateEffect = () =>
  start(finish(SubscriptionRef.updateEffect(ref, (value) => Effect.as(Effect.yieldNow, value + 1))))

export const subscribe = () => {
  if (subscribers.length === 2) return
  const index = subscribers.length
  const from = SubscriptionRef.getUnsafe(ref)
  const fiber = world.fork(Stream.runForEach(SubscriptionRef.changes(ref), (value) => {
    seen = seen.map((values, other) => other === index ? [...values, value] : values)
    return index === 0 ? Effect.void : Effect.yieldNow
  }))
  subscribers = [...subscribers, { from, fiber }]
}

export const interruptSubscriber = () => {
  if (interrupts > 0 || subscribers.length === 0) return
  interrupts++
  subscribers[subscribers.length - 1].fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
  settle()
}

const isActive = ({ fiber }: Subscriber) => fiber.pollUnsafe() === undefined

export const countsEveryUpdate = () => SubscriptionRef.getUnsafe(ref) === finished

export const receivesInOrder = () =>
  seen.every((values) => values.every((value, index) => index === 0 || values[index - 1] < value))

const everyoneCaughtUp = () =>
  updates.length === 0 &&
  subscribers.every((subscriber, index) =>
    !isActive(subscriber) || seen[index].at(-1) === SubscriptionRef.getUnsafe(ref)
  )

/** @leadsTo everyoneCaughtUp */
export const someoneIsBehind = () => !everyoneCaughtUp()

/** @refines ./SubscriptionRef.tla */
export const refinesSubscriptionRef = () => ({
  current: SubscriptionRef.getUnsafe(ref),
  subscribers: new Set([1, 2].filter((id) => id <= subscribers.length && isActive(subscribers[id - 1]))),
  from: [0, 1].map((index) => index < subscribers.length ? subscribers[index].from : 0),
  next: seen.map((values) => values.length === 0 ? 0 : values[values.length - 1] + 1),
  seen: seen.map((values) => new Set(values))
})
