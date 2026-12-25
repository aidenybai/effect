// @mutant PubSub.ts :: if (published && last) Deferred => if (published) Deferred
// @mutant PubSub.ts :: this.subscribers = this.subscriberCount => this.subscribers = 1
// @mutant PubSub.ts :: this.removeUnsafe(deferred)) => void 0)
// @mutant PubSub.ts :: MutableList.remove(self.pollers, deferred) => void 0
import { PubSubClients } from "./PubSubClients.ts"

const clients = new PubSubClients({ capacity: 1 })
clients.subscribe(0)
clients.subscribe(1)
let takes = 0
let interrupts = 0

export const publish = (count: 1 | 2) => {
  if (clients.published + count > 3) return
  clients.publish(count)
}

export const take = (subscriber: 0 | 1) => {
  if (takes === 3 || !clients.isActive(subscriber)) return
  takes++
  clients.take(subscriber)
}

export const interruptPublisher = (index: 0 | 1) => {
  if (interrupts > 0 || index >= clients.publishers.length) return
  interrupts++
  clients.interruptPublisher(index)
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

export const countsAreRight = () => clients.isCountRight

export const answersAreRight = () => !clients.isWrong

/** @refines ./PubSubOne.tla */
export const refinesPubSub = () => clients.contract
