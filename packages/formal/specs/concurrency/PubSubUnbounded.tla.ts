// @mutant PubSub.ts :: this.self.publisherTail.subscribers -= 1 => void 0
// @mutant PubSub.ts :: this.publisherTail.subscribers += 1 => this.publisherTail.subscribers = 1
import { PubSubClients } from "./PubSubClients.ts"

const clients = new PubSubClients({ capacity: Infinity })
clients.subscribe(0)
let takes = 0
let leaves = 0
let joins = 0

export const subscribe = () => {
  if (joins > 0) return
  joins++
  clients.subscribe(1)
}

export const unsubscribe = (subscriber: 0 | 1) => {
  if (leaves > 0 || !clients.isActive(subscriber)) return
  leaves++
  clients.unsubscribe(subscriber)
}

export const publish = (count: 1 | 2) => {
  if (clients.published + count > 3) return
  clients.publish(count)
}

export const take = (subscriber: 0 | 1) => {
  if (takes === 2 || !clients.isActive(subscriber)) return
  takes++
  clients.take(subscriber)
}

export const takeAll = (subscriber: 0 | 1) => {
  if (takes === 2 || !clients.isActive(subscriber)) return
  takes++
  clients.takeAll(subscriber)
}

/** @fair */
export const run = (index: 0 | 1) => clients.run(index)

export const deliversInOrder = () => clients.isInOrder

export const nobodyWaitsForNothing = () => clients.isQuiet

export const countsAreRight = () => clients.isCountRight

export const answersAreRight = () => !clients.isWrong

/** @refines ./PubSubUnbounded.tla */
export const refinesPubSub = () => clients.contract
