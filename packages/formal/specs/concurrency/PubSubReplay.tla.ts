// @mutant PubSub.ts :: if (entry.index > this.newestIndex) => if (true)
// @mutant PubSub.ts :: const slides = this.buffer.index - this.slideIndex => const slides = 0
import * as Effect from "effect/Effect"
import * as PubSub from "effect/PubSub"
import { ReplayClients } from "./ReplayClients.ts"

const clients = new ReplayClients({ capacity: 2, replay: 2, isSliding: true })
let takes = 0

export const subscribe = () =>
  clients.subscribe(clients.subscribers[0] === undefined && clients.left.length === 0 ? 0 : 1)

export const unsubscribe = () => clients.unsubscribe(0)

export const publish = () => {
  if (clients.accepted < 4 && !clients.isRefused) clients.publish()
}

const subscription = (subscriber: 0 | 1) => clients.subscribers[subscriber]!.subscription

export const take = (subscriber: 0 | 1) => {
  if (takes === 2 || clients.available(subscriber).length === 0) return
  takes++
  clients.take(subscriber, 1, Effect.map(PubSub.take(subscription(subscriber)), (message) => [message]))
}

export const takeAll = (subscriber: 0 | 1) => {
  const count = clients.available(subscriber).length
  if (takes === 2 || count === 0) return
  takes++
  clients.take(subscriber, count, PubSub.takeAll(subscription(subscriber)))
}

export const takeUpToTwo = (subscriber: 0 | 1) => {
  const count = clients.available(subscriber).length
  if (takes === 2 || count < 2) return
  takes++
  clients.take(subscriber, 2, PubSub.takeUpTo(subscription(subscriber), 2))
}

export const deliversInOrder = () => clients.isInOrder

export const takesReturnWhatIsThere = () => !clients.isWrong

export const countsAreRight = () => clients.isCountRight

/** @refines ./PubSubReplay.tla */
export const refinesReplay = () => clients.contract
