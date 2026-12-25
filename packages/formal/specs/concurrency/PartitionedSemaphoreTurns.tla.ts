// Three requests that all wait, so that the groups take turns, and a request
// for two permits gets them one by one.
// @mutant PartitionedSemaphore.ts :: partial = waiter => partial = undefined
// @mutant PartitionedSemaphore.ts :: let state = iterator.next() => iterator = partitions[Symbol.iterator](); let state = iterator.next()
import { PartitionClients } from "./PartitionClients.ts"

const clients = new PartitionClients()
clients.take(1, 1)
clients.take(1, 2)
let expected = 3

/** @fair */
export const take = (permits: 1 | 2, group: 1 | 2) => {
  if (expected === 0) return
  expected--
  clients.take(permits, group)
}

/** @fair */
export const release = (index: 0 | 1) => {
  if (expected === 0) clients.release(index)
}

/** A group that waits all the time has a turn between two turns of another one that does. */
export const takesTurns = () => !clients.isUnfair

/** @eventually */
export const everyoneIsServed = () => expected === 0 && clients.waiting.length === 0
