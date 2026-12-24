// Fibers that run several operations each, one of which may yield anywhere, as
// a fiber does when it has used up its operation budget.
// A producer yields between its offers. Without that, an offer it makes while a
// take resumes it can overtake: repros/bugs/concurrency-queue-offer-overtakes.ts.
// No producer interrupts a consumer, which can lose a message:
// repros/bugs/concurrency-queue-take-interrupted-by-producer.ts.
// @mutant Queue.ts :: return core.isExit(effect) ? (effect as unknown as core.Primitive)[core.evaluate](fiber) : effect => return effect
// @mutant Queue.ts :: ? (exit as unknown as core.Primitive)[core.evaluate](fiber) => ? internalEffect.andThen(internalEffect.void, exit)
import * as Effect from "effect/Effect"
import * as Queue from "effect/Queue"
import { PreemptedWorld } from "./PreemptedWorld.ts"
import { QueueClients } from "./QueueClients.ts"

const world = new PreemptedWorld()
const clients = new QueueClients({ capacity: 1 }, world)
let started = 0
let interrupts = 0
let yields = 0

const take = Effect.map(Queue.take(clients.queue), (message) => [message])
const takeBatch = Queue.takeBetween(clients.queue, 1, 2)

const starts = [
  () => clients.consume(Effect.andThen(clients.record(take), take)),
  () => clients.produce(2),
  () => clients.consume(takeBatch),
  () => clients.produce(1)
]

/** @fair */
export const start = () => {
  if (started < starts.length) starts[started++]()
}

/** The fiber that runs next yields after `steps` operations. */
export const useUpBudget = (steps: 1 | 2 | 3 | 4 | 5) => {
  if (yields > 0) return
  yields++
  world.budget = steps
}

export const interruptConsumer = (index: 0 | 1) => {
  if (interrupts > 0 || index >= clients.consumers.length) return
  interrupts++
  clients.interruptConsumer(index)
}

/** @fair */
export const run = (index: 0 | 1 | 2) => clients.run(index)

export const deliversInOrder = () => clients.isInOrder

export const nobodyWaitsForNothing = () => clients.isQuiet

/** @refines ./QueueOne.tla */
export const refinesQueue = () => clients.contract
