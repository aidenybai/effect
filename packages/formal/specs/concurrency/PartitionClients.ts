/**
 * Requests from two groups for the two permits of a real PartitionedSemaphore.
 * The semaphore doesn't tell which waiting request has a part of its permits,
 * so this also follows whose turn it is.
 */
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as PartitionedSemaphore from "effect/PartitionedSemaphore"
import { World } from "../../src/World.ts"

interface Request {
  readonly permits: number
  readonly group: number
}

interface Waiting {
  readonly id: number
  readonly group: number
  readonly fiber: Fiber.Fiber<void>
}

/** @stability unstable */
export class PartitionClients {
  readonly world = new World()
  readonly semaphore = PartitionedSemaphore.makeUnsafe<number>({ permits: 2 })
  requests: Array<Request> = []
  waiting: Array<Waiting> = []
  holding: Array<number> = []
  /** The waiting request that has one of its two permits, and the one whose turn began. */
  started = 0
  inTurn = 0
  /** The waiting groups in the order of their turns. */
  turns: Array<number> = []
  next = 0
  /** [turn, waits]: the first group had a turn since the last turn of the second. */
  passed: Array<readonly [number, number]> = []
  isUnfair = false

  get free(): number {
    return this.world.sync(this.semaphore.available)
  }

  take(permits: number, group: number): void {
    const free = this.free
    this.requests = [...this.requests, { permits, group }]
    const id = this.requests.length
    const fiber = this.world.fork(Effect.map(this.semaphore.take(group, permits), () => this.onAcquired(id)))
    if (fiber.pollUnsafe() !== undefined) return
    this.waiting = [...this.waiting, { id, group, fiber }]
    if (free > 0) this.started = id
    if (!this.turns.includes(group)) this.turns = [...this.turns, group]
  }

  release(index: number): void {
    if (index >= this.holding.length) return
    const id = this.holding[index]
    this.holding = this.holding.filter((other) => other !== id)
    this.world.fork(this.semaphore.release(this.requests[id - 1].permits))
    this.settle()
  }

  interrupt(index: number): void {
    const { fiber, id } = this.waiting[index]
    this.leave(id)
    fiber.interruptUnsafe()
    this.settle()
  }

  /** The variables of PartitionedSemaphore.tla. */
  get view() {
    return {
      free: this.free,
      need: this.requests.map(({ permits }) => permits),
      group: this.requests.map(({ group }) => group),
      got: this.requests.map(({ permits }, index) =>
        this.holding.includes(index + 1) ? permits : this.started === index + 1 ? 1 : 0
      ),
      waiting: new Set(this.waiting.map(({ id }) => id)),
      holding: new Set(this.holding)
    }
  }

  private onAcquired(id: number): void {
    if (this.waiting.some((request) => request.id === id)) {
      if (this.inTurn !== id) this.startTurn(this.requests[id - 1].group)
      this.leave(id)
    }
    this.holding = [...this.holding, id]
  }

  private leave(id: number): void {
    const { group } = this.requests[id - 1]
    this.waiting = this.waiting.filter((request) => request.id !== id)
    if (this.started === id) this.started = 0
    if (this.inTurn === id) this.inTurn = 0
    if (this.waiting.some((request) => request.group === group)) return
    if (this.turns.indexOf(group) < this.next) this.next--
    this.turns = this.turns.filter((other) => other !== group)
    // A group that was empty for a moment can have another turn right away:
    // repros/bugs/concurrency-partitioned-semaphore-starvation.ts.
    this.passed = this.passed.filter((pair) => !pair.includes(group))
  }

  private startTurn(group: number): void {
    this.next = this.turns.indexOf(group) + 1
    if (this.passed.some(([turn]) => turn === group)) this.isUnfair = true
    this.passed = [
      ...this.passed.filter(([, waits]) => waits !== group),
      ...this.turns.filter((other) => other !== group).map((other): readonly [number, number] => [group, other])
    ]
  }

  /** Finds the request that has the permit which is neither free nor held. */
  private settle(): void {
    const held = this.holding.reduce((sum, id) => sum + this.requests[id - 1].permits, 0)
    if (this.started > 0 || this.waiting.length === 0 || this.free + held === 2) return
    const group = this.turns[this.next % this.turns.length]
    this.startTurn(group)
    this.started = this.waiting.find((request) => request.group === group)!.id
    this.inTurn = this.started
  }
}
