// @mutant Queue.ts :: if (n === 0) return false => if (n === 0) { self.state.offers.delete(entry); return false }
// @mutant Queue.ts :: Math.min(min, self.capacity || 1) => 1
import { QueueClients } from "./QueueClients.ts"

const clients = new QueueClients({ capacity: 2 })
let offers = 0
let takes = 0
let interrupts = 0

export const offer = (count: 1 | 2 | 3) => {
  if (offers === 3 || clients.offered + count > 4) return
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

export const interruptProducer = (index: 0 | 1 | 2) => {
  if (interrupts > 0 || index >= clients.producers.length) return
  interrupts++
  clients.interruptProducer(index)
}

export const interruptConsumer = (index: 0 | 1 | 2) => {
  if (interrupts > 0 || index >= clients.consumers.length) return
  interrupts++
  clients.interruptConsumer(index)
}

/** @fair */
export const run = (index: 0 | 1) => clients.run(index)

export const deliversInOrder = () => clients.isInOrder

export const nobodyWaitsForNothing = () => clients.isQuiet

export const answersAreRight = () => !clients.isWrong

/** @refines ./Queue.tla */
export const refinesQueue = () => clients.contract
