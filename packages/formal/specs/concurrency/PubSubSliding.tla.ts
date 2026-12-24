// A batch that doesn't fit is published only while no subscriber waits. Otherwise
// the PubSub drops a message although it has room for it:
// repros/bugs/concurrency-pubsub-sliding-drops-with-room.ts.
// @mutant PubSub.ts :: this.slidingPublishUnsafe(pubsub, elements) => void elements
import { PubSubClients } from "./PubSubClients.ts"

const clients = new PubSubClients({ capacity: 2, strategy: "sliding" })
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
  if (clients.published + count > 3 || (clients.consumers.length > 0 && count > 2 - clients.slots && count > 1)) return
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

/** @refines ./PubSubSliding.tla */
export const refinesPubSub = () => clients.contract
