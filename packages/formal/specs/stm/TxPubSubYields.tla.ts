// @mutant TxSubscriptionRef.ts :: TxPubSub.releaseSubscriber(self.pubsub, queue) => TxQueue.shutdown(queue)
import * as Chunk from "effect/Chunk"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Option from "effect/Option"
import * as Stream from "effect/Stream"
import * as TxPubSub from "effect/TxPubSub"
import * as TxQueue from "effect/TxQueue"
import * as TxSubscriptionRef from "effect/TxSubscriptionRef"
import { check } from "../../src/World.ts"
import { EagerWorld } from "./EagerWorld.ts"

const world = new EagerWorld()
const pubsub = world.sync(TxPubSub.bounded<number>(1))
const ref = world.sync(TxSubscriptionRef.make(7))
let isInterrupted = false
let isPublished = false
let got: number | undefined = undefined
let fiber: Fiber.Fiber<void> | undefined = undefined

const keep = (value: number) => {
  got = value
}
const bodies = {
  subscribe: Effect.scoped(Effect.flatMap(TxPubSub.subscribe(pubsub), TxQueue.take)),
  /** It runs `TxSubscriptionRef.changes`, so that one is interrupted at each of its operations too. */
  changesStream: Effect.map(Stream.runHead(TxSubscriptionRef.changesStream(ref)), Option.getOrThrow)
}

/** @fair */
export const fork = (body: keyof typeof bodies) => {
  if (fiber === undefined) fiber = world.forkEager(Effect.map(bodies[body], keep))
}

export const interrupt = () => {
  if (fiber === undefined || isInterrupted || fiber.pollUnsafe() !== undefined) return
  isInterrupted = true
  fiber.interruptUnsafe()
}

/** The subscriber waits for this message. `TxPubSub.tla.ts` publishes at any time. @fair */
export const publish = () => {
  if (isPublished || !world.idle || pubsub.subscribersRef.value.length === 0) return
  isPublished = true
  world.fork(TxPubSub.publish(pubsub, 7))
}

/** @fair */
export const run = (index: 0 | 1) => {
  if (index < world.tasks.length) world.runTask(index)
}

export const getsTheMessage = () => {
  check(got === undefined || got === 7, "the message or the current value")
  for (const queue of pubsub.subscribersRef.value) check(Chunk.size(queue.items.ref.value) <= 1, "holds one message")
}

/** However the subscriber ends, it leaves no subscription behind. */
export const unsubscribes = () =>
  fiber?.pollUnsafe() === undefined ||
  (pubsub.subscribersRef.value.length === 0 && ref.pubsub.subscribersRef.value.length === 0)

/** @eventually */
export const ends = () => fiber?.pollUnsafe() !== undefined && (isInterrupted || got === 7)
