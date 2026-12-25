// @mutant Queue.ts :: if (remaining.length === 0 || self.strategy === "dropping") { => if (remaining.length === 0) {
// @mutant Queue.ts :: if (i < free) { => if (i <= free) {
import { QueueClients } from "./QueueClients.ts"

const clients = new QueueClients({ capacity: 2, strategy: "dropping" })
let offers = 0
let takes = 0
let ends = 0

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

export const takeAll = () => {
  if (takes === 2) return
  takes++
  clients.takeAll()
}

export const end = () => {
  if (ends === 1) return
  ends++
  clients.end()
}

/** @fair */
export const run = (index: 0 | 1) => clients.run(index)

export const deliversInOrder = () => clients.isInOrder

export const nobodyWaitsForNothing = () => clients.isQuiet

export const producersNeverWait = () => clients.producers.length === 0

export const answersAreRight = () => !clients.isWrong

/** @refines ./QueueDropping.tla */
export const refinesQueue = () => clients.contract
