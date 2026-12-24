// Any order of three requests, releases and one interruption.
// @mutant PartitionedSemaphore.ts :: releaseUnsafe(permits - entry.permits) => releaseUnsafe(permits)
// @mutant PartitionedSemaphore.ts :: waitingPermits -= entry.permits => void 0
import { PartitionClients } from "./PartitionClients.ts"

const clients = new PartitionClients()
let interrupts = 0

export const take = (permits: 1 | 2, group: 1 | 2) => {
  if (clients.requests.length < 3) clients.take(permits, group)
}

/** @fair */
export const release = (index: 0 | 1) => {
  clients.release(index)
}

export const interrupt = (index: 0 | 1) => {
  if (interrupts > 0 || index >= clients.waiting.length) return
  interrupts++
  clients.interrupt(index)
}

const isServed = () => clients.waiting.length === 0

/** @leadsTo isServed */
export const someoneWaits = () => clients.waiting.length > 0

/** @refines ./PartitionedSemaphore.tla */
export const refinesPartitionedSemaphore = () => clients.view
