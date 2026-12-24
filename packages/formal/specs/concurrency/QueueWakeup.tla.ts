// Consumers that take one message each. Messages come one by one or in pairs.
// @mutant Queue.ts :: if (self.scheduleRunning || self.state._tag === "Done" || self.state.takers.size === 0) { => if (self.scheduleRunning || self.state._tag === "Done" || self.state.takers.size !== 1) {
// @mutant Queue.ts :: if (self.state._tag !== "Done") self.state.takers.delete(taker) => void 0
import { QueueClients } from "./QueueClients.ts"

const clients = new QueueClients({ capacity: 2 })
let offers = 0
let takes = 0
let interrupts = 0

export const offer = () => {
  if (offers === 3) return
  offers++
  clients.offer(1)
}

export const take = () => {
  if (takes === 3) return
  takes++
  clients.take()
}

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
export const run = () => clients.run(0)

export const deliversInOrder = () => clients.isInOrder

export const nobodyWaitsForNothing = () => clients.isQuiet

const isServed = () => clients.waiting === 0 || clients.buffer.length === 0

/** @leadsTo isServed */
export const starves = () => !isServed()

/** @refines ./QueueWakeup.tla */
export const refinesWakeup = () => ({
  waiting: clients.waiting,
  buffered: clients.buffer.length,
  suspended: clients.pending.length,
  scheduled: (clients.queue as any).scheduleRunning as boolean
})
