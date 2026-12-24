// Docs: `Queue` "hands each value to one consumer in offer order".
// Here: 4 is offered (and suspended) before 5, and 5 is delivered first. A take
// that frees two slots admits the first suspended offer and resumes its fiber,
// which offers again into the second slot before the next suspended offer gets it.
import * as Effect from "effect/Effect"
import * as Queue from "effect/Queue"

const offered: Array<number> = []
const taken = await Effect.runPromise(Effect.gen(function*() {
  const queue = yield* Queue.bounded<number>(2)
  const offer = (n: number) =>
    Effect.suspend(() => {
      offered.push(n)
      return Queue.offer(queue, n)
    })
  yield* offer(1)
  yield* offer(2)
  yield* Effect.forkChild(Effect.andThen(offer(3), offer(5)), { startImmediately: true })
  yield* Effect.forkChild(offer(4), { startImmediately: true })
  const taken: Array<number> = []
  while (taken.length < 5) taken.push(...yield* Queue.takeAll(queue))
  return taken
}))

console.log("offered", JSON.stringify(offered), "taken", JSON.stringify(taken))
process.exitCode = JSON.stringify(offered) === JSON.stringify(taken) ? 0 : 1
