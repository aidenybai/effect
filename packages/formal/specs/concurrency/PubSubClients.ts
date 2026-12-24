/**
 * Publishers and subscribers of one real PubSub. Each operation runs in a fiber
 * of its own, so a model that calls the methods as actions reaches every order
 * of operations and interruptions.
 */
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as MutableList from "effect/MutableList"
import * as Option from "effect/Option"
import * as PubSub from "effect/PubSub"
import * as Scope from "effect/Scope"
import { PreemptedWorld } from "./PreemptedWorld.ts"

interface Subscriber {
  readonly subscription: PubSub.Subscription<number>
  readonly scope: Scope.Closeable
}

export const replaceAt = <A>(values: ReadonlyArray<A>, index: number, value: A): Array<A> =>
  values.map((other, at) => at === index ? value : other)

/** The value that ends the PubSub. Messages are numbered from 1. */
const final = 0

export class PubSubClients {
  readonly world: PreemptedWorld
  readonly pubsub: PubSub.PubSub<number>
  readonly strategy: "suspend" | "dropping" | "sliding"
  published = 0
  gone: Array<number> = []
  state: "Open" | "Ended" | "Down" = "Open"
  subscribers: Array<Subscriber | undefined> = [undefined, undefined]
  before: Array<Array<number>> = [[], []]
  received: Array<Array<number>> = [[], []]
  missed: Array<Array<number>> = [[], []]
  /** Fibers that have not finished. */
  publishers: Array<{ readonly fiber: Fiber.Fiber<unknown, unknown>; readonly messages: ReadonlyArray<number> }> = []
  consumers: Array<{ readonly fiber: Fiber.Fiber<unknown, unknown>; readonly subscriber: number }> = []
  isWrong = false

  constructor(
    options: {
      readonly capacity: number
      readonly strategy?: "suspend" | "dropping" | "sliding"
      readonly replay?: number
    },
    world = new PreemptedWorld()
  ) {
    this.world = world
    this.strategy = options.strategy ?? "suspend"
    const make = { suspend: PubSub.bounded, dropping: PubSub.dropping, sliding: PubSub.sliding }[this.strategy]
    this.pubsub = this.now(make<number>(options))
  }

  /** Runs an effect that finishes at once. */
  private now<A>(effect: Effect.Effect<A>): A {
    return Option.getOrThrow(Exit.getSuccess(this.world.fork(effect).pollUnsafe()!))
  }

  get pending(): Array<number> {
    const { publishers } = this.pubsub.strategy as any
    return publishers === undefined ? [] : MutableList.toArray(publishers).map(([message]: any) => message)
  }

  get accepted(): Array<number> {
    const others = [...this.pending, ...this.gone]
    return Array.from({ length: this.published }, (_, index) => index + 1).filter((message) =>
      !others.includes(message)
    )
  }

  isActive(subscriber: number): boolean {
    return this.subscribers[subscriber] !== undefined
  }

  /** What the subscription would poll, read without polling. */
  inbox(subscriber: number): Array<number> {
    if (!this.isActive(subscriber)) return []
    const hub = this.pubsub.pubsub as any
    const own = this.subscribers[subscriber]!.subscription.subscription as any
    const messages: Array<number> = []
    if ("publisherTail" in hub) {
      for (let node = own.subscriberHead; node !== hub.publisherTail; node = node.next) {
        if (typeof node.next.value === "number") messages.push(node.next.value)
      }
    } else if ("array" in hub) {
      for (let at = Math.max(own.subscriberIndex, hub.subscribersIndex); at < hub.publisherIndex; at++) {
        messages.push(hub.array[at % hub.capacity])
      }
    } else if (!own.isEmpty()) {
      messages.push(hub.value)
    }
    return messages
  }

  get slots(): number {
    return new Set([...this.inbox(0), ...this.inbox(1)]).size
  }

  isWaiting(subscriber: number): boolean {
    return this.consumers.some((consumer) => consumer.subscriber === subscriber)
  }

  private settle() {
    for (const { fiber, messages } of this.publishers) {
      const exit = fiber.pollUnsafe()
      if (exit !== undefined && !this.isRightAnswer(exit, messages)) this.isWrong = true
    }
    this.publishers = this.publishers.filter(({ fiber }) => fiber.pollUnsafe() === undefined)
    this.consumers = this.consumers.filter(({ fiber }) => fiber.pollUnsafe() === undefined)
  }

  /** A publisher learns whether all its messages were accepted, unless it is interrupted. */
  private isRightAnswer(exit: Exit.Exit<unknown, unknown>, messages: ReadonlyArray<number>) {
    const isRefused = messages.some((message) => this.gone.includes(message))
    const isAnswered = isRefused || messages.every((message) => this.accepted.includes(message))
    return isAnswered && (Exit.isSuccess(exit) ? exit.value === !isRefused : isRefused && Exit.hasInterrupts(exit))
  }

  subscribe(subscriber: number) {
    if (this.state === "Down" || this.isActive(subscriber)) return
    const before = this.accepted
    const scope = Scope.makeUnsafe()
    const subscription = this.now(Scope.provide(PubSub.subscribe(this.pubsub), scope))
    this.subscribers = replaceAt(this.subscribers, subscriber, { subscription, scope })
    this.before = replaceAt(this.before, subscriber, before)
    this.received = replaceAt(this.received, subscriber, [])
    this.missed = replaceAt(this.missed, subscriber, [])
  }

  unsubscribe(subscriber: number) {
    if (!this.isActive(subscriber)) return
    const { scope } = this.subscribers[subscriber]!
    this.world.fork(Scope.close(scope, Exit.void))
    this.subscribers = replaceAt(this.subscribers, subscriber, undefined)
    this.settle()
  }

  publish(count: number) {
    const messages = Array.from({ length: count }, (_, index) => this.published + index + 1)
    const isOpen = this.state === "Open"
    this.published += count
    const fiber = this.world.fork(
      count === 1 ? PubSub.publish(this.pubsub, messages[0]) : PubSub.publishAll(this.pubsub, messages)
    )
    this.publishers = [...this.publishers, { fiber, messages }]
    if (!isOpen) this.gone = [...this.gone, ...messages]
    else this.noteDiscarded(messages)
    this.settle()
  }

  /** Neither a dropping nor a sliding PubSub reports the messages it discards. */
  private noteDiscarded(messages: ReadonlyArray<number>) {
    if (this.strategy === "dropping" && this.subscribers.some((subscriber) => subscriber !== undefined)) {
      const kept = [0, 1].flatMap((subscriber) => [...this.inbox(subscriber), ...this.received[subscriber]])
      this.gone = [...this.gone, ...messages.filter((message) => !kept.includes(message))]
    }
    if (this.strategy === "sliding") {
      for (const subscriber of [0, 1]) {
        if (!this.isActive(subscriber)) continue
        const known = [...this.before[subscriber], ...this.received[subscriber], ...this.inbox(subscriber)]
        this.missed = replaceAt(this.missed, subscriber, this.accepted.filter((message) => !known.includes(message)))
      }
    }
  }

  private consume(subscriber: number, effect: Effect.Effect<ReadonlyArray<number>>) {
    const fiber = this.world.fork(this.record(subscriber, effect))
    this.consumers = [...this.consumers, { fiber, subscriber }]
    this.settle()
  }

  record(subscriber: number, effect: Effect.Effect<ReadonlyArray<number>>): Effect.Effect<void> {
    return Effect.map(effect, (messages) => {
      const own = messages.filter((message) => message !== final)
      this.received = replaceAt(this.received, subscriber, [...this.received[subscriber], ...own])
      if (own.length < messages.length && (this.state !== "Ended" || this.inbox(subscriber).length > 0)) {
        this.isWrong = true
      }
    })
  }

  take(subscriber: number) {
    if (!this.isActive(subscriber)) return
    const { subscription } = this.subscribers[subscriber]!
    this.consume(subscriber, Effect.map(PubSub.take(subscription), (message) => [message]))
  }

  takeAll(subscriber: number) {
    if (!this.isActive(subscriber)) return
    this.consume(subscriber, PubSub.takeAll(this.subscribers[subscriber]!.subscription))
  }

  takeUpTo(subscriber: number, max: number) {
    if (!this.isActive(subscriber)) return
    this.consume(
      subscriber,
      Effect.map(PubSub.takeUpTo(this.subscribers[subscriber]!.subscription, max), (messages) => {
        if (messages.length > max) this.isWrong = true
        return messages
      })
    )
  }

  interruptPublisher(index: number) {
    if (index >= this.publishers.length) return
    const { fiber, messages } = this.publishers[index]
    const { pending } = this
    fiber.interruptUnsafe()
    this.gone = [...this.gone, ...messages.filter((message) => pending.includes(message))]
    this.settle()
  }

  interruptConsumer(index: number) {
    if (index >= this.consumers.length) return
    this.consumers[index].fiber.interruptUnsafe()
    this.settle()
  }

  end() {
    if (this.state !== "Open") return
    const { pending } = this
    this.state = "Ended"
    PubSub.endUnsafe(this.pubsub, final)
    this.gone = [...this.gone, ...pending]
    this.settle()
  }

  shutdown() {
    if (this.state === "Down") return
    const { pending } = this
    this.state = "Down"
    this.world.fork(PubSub.shutdown(this.pubsub))
    this.gone = [...this.gone, ...pending]
    this.subscribers = [undefined, undefined]
    this.settle()
  }

  run(index: number) {
    this.world.runTask(index)
    this.settle()
  }

  get isInOrder(): boolean {
    return this.received.every((messages) =>
      messages.every((message, index) => index === 0 || messages[index - 1] < message)
    )
  }

  /**
   * A subscriber waits only for messages that aren't there, a publisher only for
   * a slot, and nobody waits for a PubSub that ended or a subscription that closed.
   */
  get isQuiet(): boolean {
    if (this.world.tasks.length > 0) return true
    if (this.state !== "Open") return this.consumers.length === 0 && this.publishers.length === 0
    return this.consumers.every(({ subscriber }) => this.isActive(subscriber) && this.inbox(subscriber).length === 0) &&
      (this.publishers.length === 0 || this.slots === this.pubsub.pubsub.capacity)
  }

  /** The counters of the PubSub agree with what subscribers can take. */
  get isCountRight(): boolean {
    if (this.pubsub.pubsub.size() !== this.slots) return false
    return this.subscribers.every((subscriber, index) =>
      subscriber === undefined || subscriber.subscription.subscription.size() === this.inbox(index).length
    )
  }

  get contract() {
    const perSubscriber = (read: (subscriber: number) => Array<number>) =>
      new Map([0, 1].map((s) => [s, new Set(read(s))]))
    return {
      published: this.published,
      accepted: new Set(this.accepted),
      pending: new Set(this.pending),
      gone: new Set(this.gone),
      active: new Set([0, 1].filter((subscriber) => this.isActive(subscriber))),
      before: perSubscriber((subscriber) => this.before[subscriber]),
      inbox: perSubscriber((subscriber) => this.inbox(subscriber)),
      received: perSubscriber((subscriber) => this.received[subscriber]),
      missed: perSubscriber((subscriber) => this.missed[subscriber]),
      state: this.state as string
    }
  }
}
