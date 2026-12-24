/**
 * Producers and consumers of one real Queue. Each operation runs in a fiber of
 * its own, so a model that calls the methods as actions reaches every order of
 * operations, wake-ups and interruptions.
 */
import type * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as MutableList from "effect/MutableList"
import * as Option from "effect/Option"
import * as Queue from "effect/Queue"
import { PreemptedWorld } from "./PreemptedWorld.ts"

interface Producer {
  readonly fiber: Fiber.Fiber<unknown, unknown>
  readonly messages: ReadonlyArray<number>
}

export class QueueClients {
  readonly world: PreemptedWorld
  readonly queue: Queue.Queue<number, Cause.Done>
  /** Messages are numbered in the order they are offered. */
  offered = 0
  taken: Array<number> = []
  gone: Array<number> = []
  /** Fibers that have not finished. */
  producers: Array<Producer> = []
  consumers: Array<Fiber.Fiber<unknown, unknown>> = []
  awaiters: Array<Fiber.Fiber<unknown, unknown>> = []
  isWrong = false

  constructor(
    options: { readonly capacity: number; readonly strategy?: "suspend" | "dropping" | "sliding" },
    world = new PreemptedWorld()
  ) {
    this.world = world
    // The queue keeps the scheduler of the fiber that makes it, so `World.sync` won't do.
    this.queue = Exit.getSuccess(this.world.fork(Queue.make<number, Cause.Done>(options)).pollUnsafe()!).pipe(
      Option.getOrThrow
    )
  }

  private get state(): any {
    return this.queue.state
  }

  get buffer(): Array<number> {
    return MutableList.toArray(this.queue.messages)
  }

  get pending(): Array<number> {
    if (this.state._tag === "Done") return []
    return [...this.state.offers].flatMap((entry: any) =>
      entry._tag === "Single" ? [entry.message] : entry.remaining.slice(entry.offset)
    )
  }

  get waiting(): number {
    return this.state._tag === "Done" ? 0 : this.state.takers.size
  }

  get isIdle(): boolean {
    return this.world.tasks.length === 0
  }

  private settle() {
    this.producers = this.producers.filter(({ fiber }) => fiber.pollUnsafe() === undefined)
    this.consumers = this.consumers.filter((fiber) => fiber.pollUnsafe() === undefined)
    this.awaiters = this.awaiters.filter((fiber) => fiber.pollUnsafe() === undefined)
  }

  /** Forgets messages that a sliding queue discarded, which it doesn't report. */
  private noteDiscarded() {
    const kept = [...this.taken, ...this.gone, ...this.buffer, ...this.pending]
    for (let message = 1; message <= this.offered; message++) {
      if (!kept.includes(message)) this.gone = [...this.gone, message]
    }
  }

  offer(count: number) {
    const messages = Array.from({ length: count }, (_, index) => this.offered + index + 1)
    this.offered += count
    const effect: Effect.Effect<ReadonlyArray<number>> = count === 1
      ? Effect.map(Queue.offer(this.queue, messages[0]), (accepted) => accepted ? [] : messages)
      : Queue.offerAll(this.queue, messages)
    const fiber = this.world.fork(Effect.map(effect, (refused) => {
      this.gone = [...this.gone, ...refused]
    }))
    this.producers = [...this.producers, { fiber, messages }]
    if (this.queue.strategy === "sliding") this.noteDiscarded()
    this.settle()
  }

  /** A producer that offers `count` messages one by one. */
  produce(count: number) {
    const messages: Array<number> = []
    const offerNext = Effect.suspend(() => {
      const message = ++this.offered
      messages.push(message)
      // `Effect.map` and `Queue.offer`
      this.world.joined = 2
      return Effect.map(Queue.offer(this.queue, message), (accepted) => {
        if (!accepted) this.gone = [...this.gone, message]
      })
    })
    let effect = offerNext
    for (let index = 1; index < count; index++) {
      effect = Effect.andThen(Effect.andThen(effect, Effect.yieldNow), offerNext)
    }
    const fiber = this.world.fork(effect)
    this.producers = [...this.producers, { fiber, messages }]
    this.settle()
  }

  record<E>(effect: Effect.Effect<ReadonlyArray<number>, E>): Effect.Effect<void, E> {
    return Effect.map(effect, (messages) => {
      this.taken = [...this.taken, ...messages]
    })
  }

  consume(effect: Effect.Effect<ReadonlyArray<number>, Cause.Done>) {
    const fiber = this.world.fork(Effect.match(this.record(effect), {
      onSuccess: () => {},
      onFailure: () => {
        if (this.state._tag !== "Done") this.isWrong = true
      }
    }))
    this.consumers = [...this.consumers, fiber]
    this.settle()
  }

  take() {
    this.consume(Effect.map(Queue.take(this.queue), (message) => [message]))
  }

  takeBetween(min: number, max: number) {
    this.consume(Effect.map(Queue.takeBetween(this.queue, min, max), (messages) => {
      const isRemainder = this.state._tag !== "Open"
      if (messages.length > max || (messages.length < Math.min(min, this.queue.capacity) && !isRemainder)) {
        this.isWrong = true
      }
      return messages
    }))
  }

  takeAll() {
    this.consume(Queue.takeAll(this.queue))
  }

  awaitDone() {
    const fiber = this.world.fork(Effect.map(Queue.await(this.queue), () => {
      if (this.state._tag !== "Done") this.isWrong = true
    }))
    this.awaiters = [...this.awaiters, fiber]
    this.settle()
  }

  interruptProducer(index: number) {
    if (index >= this.producers.length) return
    const { fiber, messages } = this.producers[index]
    const pending = this.pending
    fiber.interruptUnsafe()
    this.gone = [...this.gone, ...messages.filter((message) => pending.includes(message))]
    this.settle()
  }

  interruptConsumer(index: number) {
    if (index >= this.consumers.length) return
    this.consumers[index].interruptUnsafe()
    this.settle()
  }

  end() {
    Queue.endUnsafe(this.queue)
    this.settle()
  }

  shutdown() {
    const buffer = this.buffer
    Queue.shutdownUnsafe(this.queue)
    this.gone = [...this.gone, ...buffer]
    this.settle()
  }

  run(index: number) {
    this.world.runTask(index)
    this.settle()
  }

  /** Whether each consumer got its messages after everything taken before. */
  get isInOrder(): boolean {
    return this.taken.every((message, index) => index === 0 || this.taken[index - 1] < message)
  }

  /**
   * With no task left, a consumer waits only for messages that are not there,
   * a producer only for a slot, and nobody waits for a queue that is done.
   */
  get isQuiet(): boolean {
    if (!this.isIdle) return true
    if (this.state._tag === "Done") {
      return this.consumers.length === 0 && this.producers.length === 0 && this.awaiters.length === 0
    }
    if (this.consumers.length !== this.waiting) return false
    for (const taker of this.state.takers) if (taker.ready()) return false
    return this.producers.length === 0 || this.buffer.length >= this.queue.capacity
  }

  get contract() {
    return {
      offered: this.offered,
      taken: new Set(this.taken),
      buffer: new Set(this.buffer),
      pending: new Set(this.pending),
      gone: new Set(this.gone),
      state: this.state._tag as string
    }
  }
}
