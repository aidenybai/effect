// Fibers that run several operations each, one of which may yield anywhere, as
// a fiber does when it has used up its operation budget.
// No subscriber is interrupted: at such a yield it can lose the messages that it
// took, repros/bugs/concurrency-pubsub-take-loses-message.ts. The fiber that
// ends the PubSub is not one that `publish` resumes, which would let the final
// message overtake: repros/bugs/concurrency-pubsub-end-overtakes.ts.
// @mutant PubSub.ts :: this.onPubSubEmptySpaceUnsafe(pubsub, subscribers) => void 0
// @mutant PubSub.ts :: self.strategy.completePollersUnsafe( => void (
import * as Effect from "effect/Effect"
import * as PubSub from "effect/PubSub"
import { PreemptedWorld } from "./PreemptedWorld.ts"
import { PubSubClients } from "./PubSubClients.ts"

const world = new PreemptedWorld()
const clients = new PubSubClients({ capacity: 1 }, world)
clients.subscribe(0)
clients.subscribe(1)
const [first, second] = clients.subscribers.map((subscriber) => subscriber!.subscription)
const final = 3
const received: Array<Array<number>> = [[], []]
let started = 0
let yields = 0

const receive = (subscriber: 0 | 1, messages: ReadonlyArray<number>) => {
  received[subscriber] = [...received[subscriber], ...messages]
}

const takeOne = Effect.map(PubSub.take(first), (message) => receive(0, [message]))

const takeUntilFinal: Effect.Effect<void> = Effect.flatMap(PubSub.takeAll(second), (messages) => {
  receive(1, messages)
  return messages.includes(final) ? Effect.void : takeUntilFinal
})

const publish = Effect.andThen(
  Effect.andThen(PubSub.publish(clients.pubsub, 1), PubSub.publish(clients.pubsub, 2)),
  PubSub.end(clients.pubsub, final)
)

const starts = [Effect.andThen(Effect.andThen(takeOne, takeOne), takeOne), publish, takeUntilFinal]

/** @fair */
export const start = () => {
  if (started < starts.length) world.fork(starts[started++])
}

/** The fiber that runs next yields after `steps` operations. */
export const useUpBudget = (steps: 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8) => {
  if (yields === 2 || world.budget > 0) return
  yields++
  world.budget = steps
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

export const deliversInOrder = () =>
  received.every((messages) => messages.every((message, index) => message === index + 1))

/** @eventually */
export const everyoneReceivesEverything = () => received.every((messages) => messages.length === final)
