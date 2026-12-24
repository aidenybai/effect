/**
 * Subscribers of one real PubSub with a replay buffer. Nobody waits here, as
 * every publish finishes at once and a take only runs when there is a message.
 */
import type * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Option from "effect/Option"
import * as PubSub from "effect/PubSub"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { replaceAt } from "./PubSubClients.ts"

interface Subscriber {
  readonly subscription: PubSub.Subscription<number>
  readonly scope: Scope.Closeable
}

export class ReplayClients {
  readonly world = new World()
  readonly pubsub: PubSub.PubSub<number>
  readonly replay: number
  readonly isSliding: boolean
  /** Messages are numbered in the order they are accepted. */
  accepted = 0
  subscribers: Array<Subscriber | undefined> = [undefined, undefined]
  /** Who has left. Nobody comes back. */
  left: Array<number> = []
  start: Array<number> = [0, 0]
  received: Array<Array<number>> = [[], []]
  missed: Array<Array<number>> = [[], []]
  /** Whether the last publish was refused. Another one would be as well until a slot is free. */
  isRefused = false
  isWrong = false

  constructor(options: { readonly capacity: number; readonly replay: number; readonly isSliding: boolean }) {
    this.replay = options.replay
    this.isSliding = options.isSliding
    this.pubsub = this.now((options.isSliding ? PubSub.sliding : PubSub.dropping)<number>(options))
  }

  private now<A>(effect: Effect.Effect<A>): A {
    return Option.getOrThrow(Exit.getSuccess(this.world.fork(effect).pollUnsafe()!))
  }

  isActive(subscriber: number): boolean {
    return this.subscribers[subscriber] !== undefined
  }

  /** The messages that are left to replay, read from a copy because reading takes them. */
  window(subscriber: number): Array<number> {
    if (!this.isActive(subscriber)) return []
    const window = this.subscribers[subscriber]!.subscription.replayWindow as any
    return Object.assign(Object.create(Object.getPrototypeOf(window)), window, { values: [...window.values] }).takeAll()
  }

  live(subscriber: number): Array<number> {
    if (!this.isActive(subscriber)) return []
    const hub = this.pubsub.pubsub as any
    const own = this.subscribers[subscriber]!.subscription.subscription as any
    if (!("array" in hub)) return own.isEmpty() ? [] : [hub.value]
    const messages: Array<number> = []
    for (let at = Math.max(own.subscriberIndex, hub.subscribersIndex); at < hub.publisherIndex; at++) {
      messages.push(hub.array[at % hub.capacity])
    }
    return messages
  }

  available(subscriber: number): Array<number> {
    return [...this.window(subscriber), ...this.live(subscriber)]
  }

  subscribe(subscriber: number) {
    if (this.isActive(subscriber) || this.left.includes(subscriber)) return
    const scope = Scope.makeUnsafe()
    const subscription = this.now(Scope.provide(PubSub.subscribe(this.pubsub), scope))
    this.subscribers = replaceAt(this.subscribers, subscriber, { subscription, scope })
    this.start = replaceAt(this.start, subscriber, Math.max(0, this.accepted - this.replay))
    this.received = replaceAt(this.received, subscriber, [])
    this.missed = replaceAt(this.missed, subscriber, [])
  }

  unsubscribe(subscriber: number) {
    if (!this.isActive(subscriber)) return
    this.now(Scope.close(this.subscribers[subscriber]!.scope, Exit.void))
    this.subscribers = replaceAt(this.subscribers, subscriber, undefined)
    this.left = [...this.left, subscriber]
    this.isRefused = false
  }

  publish() {
    const before = [this.available(0), this.available(1)]
    this.isRefused = !this.now(PubSub.publish(this.pubsub, this.accepted + 1))
    if (this.isRefused) return
    this.accepted++
    for (const subscriber of [0, 1]) {
      if (!this.isActive(subscriber)) continue
      const after = this.available(subscriber)
      this.missed = replaceAt(this.missed, subscriber, [
        ...this.missed[subscriber],
        ...before[subscriber].filter((message) => !after.includes(message))
      ])
    }
  }

  /** Runs one of the takes, which must return the first `count` messages. */
  take(subscriber: number, count: number, effect: Effect.Effect<ReadonlyArray<number>>) {
    const messages = this.now(effect)
    if (messages.length !== count) this.isWrong = true
    this.isRefused = false
    this.received = replaceAt(this.received, subscriber, [...this.received[subscriber], ...messages])
  }

  get isInOrder(): boolean {
    return this.received.every((messages) =>
      messages.every((message, index) => index === 0 || messages[index - 1] < message)
    )
  }

  get isCountRight(): boolean {
    return this.subscribers.every((subscriber, index) =>
      subscriber === undefined ||
      Option.contains(PubSub.remainingUnsafe(subscriber.subscription), this.available(index).length)
    )
  }

  get contract() {
    const perSubscriber = (read: (subscriber: number) => Array<number>) =>
      new Map([0, 1].map((s) => [s, new Set(read(s))]))
    return {
      accepted: this.accepted,
      active: new Set([0, 1].filter((subscriber) => this.isActive(subscriber))),
      start: new Map([0, 1].map((subscriber) => [subscriber, this.start[subscriber]])),
      replay: perSubscriber((subscriber) => this.window(subscriber)),
      live: perSubscriber((subscriber) => this.live(subscriber)),
      received: perSubscriber((subscriber) => this.received[subscriber]),
      missed: perSubscriber((subscriber) => this.missed[subscriber])
    }
  }
}
