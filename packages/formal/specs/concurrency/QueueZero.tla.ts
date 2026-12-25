// A queue that holds nothing: a producer waits until a consumer takes.
// `offerAll` runs only while no consumer waits. With consumers waiting it can
// leave one of them beside a pending message: repros/bugs/concurrency-queue-zero-capacity-stuck.ts.
// @mutant Queue.ts :: if (self.capacity <= 0 && self.state.takers.size > (self.strategy === "sliding" ? 0 : self.messages.length)) { => if (false) {
// @mutant Queue.ts :: if (entry.offset === entry.remaining.length) { => if (true) {
// @mutant Queue.ts :: if (self.state._tag === "Closing" && offers.size === 0 && self.messages.length === 0) { => if (false) {
import { QueueClients } from "./QueueClients.ts"

const clients = new QueueClients({ capacity: 0 })
let offers = 0
let takes = 0
let interrupts = 0
let ends = 0

export const offer = (count: 1 | 2) => {
  if (offers === 3 || (count > 1 && clients.waiting > 0)) return
  offers++
  clients.offer(count)
}

export const take = () => {
  if (takes === 3) return
  takes++
  clients.take()
}

export const takeAll = () => {
  if (takes === 3) return
  takes++
  clients.takeAll()
}

export const end = () => {
  if (ends === 1) return
  ends++
  clients.end()
}

export const interruptProducer = (index: 0 | 1) => {
  if (interrupts > 0 || index >= clients.producers.length) return
  interrupts++
  clients.interruptProducer(index)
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

export const holdsNothing = () => clients.buffer.length === 0

export const answersAreRight = () => !clients.isWrong

/** @refines ./QueueZero.tla */
export const refinesQueue = () => clients.contract
