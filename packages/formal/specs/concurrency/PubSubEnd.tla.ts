// Shutdown only while no publisher is suspended. Otherwise it admits that
// publisher first, so the publisher succeeds and a waiting take can still
// receive the message:
// repros/bugs/concurrency-pubsub-shutdown-publisher-succeeds.ts.
// @mutant PubSub.ts :: if (last) Deferred.doneUnsafe(deferred, Exit.succeed(false)) => void last
// @mutant PubSub.ts :: MutableRef.set(self.ended, Option.some(value)) => void value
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
  if (takes === 2 || !clients.isActive(subscriber)) return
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

export const end = () => clients.end()

export const shutdown = () => {
  if (clients.publishers.length > 0) return
  clients.shutdown()
}

/** @fair */
export const run = (index: 0 | 1) => clients.run(index)

export const deliversInOrder = () => clients.isInOrder

export const nobodyWaitsForNothing = () => clients.isQuiet

export const countsAreRight = () => clients.isCountRight

export const answersAreRight = () => !clients.isWrong

const isSettled = () => clients.publishers.length + clients.consumers.length === 0

/** @leadsTo isSettled */
export const stillWaits = () => clients.state !== "Open" && !isSettled()

/** @refines ./PubSubOne.tla */
export const refinesPubSub = () => clients.contract
