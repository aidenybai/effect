// The ways a queue ends, with consumers, producers and awaiters suspended.
// @mutant Queue.ts :: finalize(self, self.state.exit, true) => void 0
// @mutant Queue.ts :: ? entry.resume(exitFalse) => ? void 0
import { QueueClients } from "./QueueClients.ts"

const clients = new QueueClients({ capacity: 1 })
let offers = 0
let takes = 0
let awaits = 0
let interrupts = 0

export const offer = (count: 1 | 2) => {
  if (offers === 2 || clients.offered + count > 2) return
  offers++
  clients.offer(count)
}

export const take = () => {
  if (takes === 2) return
  takes++
  clients.take()
}

export const takeAtLeastTwo = () => {
  if (takes === 2) return
  takes++
  clients.takeBetween(2, 3)
}

export const awaitDone = () => {
  if (awaits === 1) return
  awaits++
  clients.awaitDone()
}

export const end = () => clients.end()

export const shutdown = () => clients.shutdown()

export const interruptProducer = () => {
  if (interrupts > 0 || clients.producers.length === 0) return
  interrupts++
  clients.interruptProducer(0)
}

export const interruptConsumer = (index: 0 | 1) => {
  if (interrupts > 0 || index >= clients.consumers.length) return
  interrupts++
  clients.interruptConsumer(index)
}

/** @fair */
export const run = (index: 0 | 1) => clients.run(index)

export const deliversInOrder = () => clients.isInOrder

export const nobodyWaitsForNothing = () => clients.isQuiet

export const answersAreRight = () => !clients.isWrong

const isDone = () => (clients.queue as any).state._tag === "Done"

const isSettled = () => clients.consumers.length + clients.producers.length + clients.awaiters.length === 0

/** @leadsTo isSettled */
export const stillWaits = () => isDone() && !isSettled()

/** @refines ./QueueOne.tla */
export const refinesQueue = () => clients.contract
