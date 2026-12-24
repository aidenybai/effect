// Docs: "Waiters are served across partitions in round-robin order", so that
// "each group should make progress without one busy group monopolizing released
// permits."
// Here: the group "busy" has one fiber that works and one that waits, and it
// gets every permit. A fiber of the group "quiet" waits until "busy" is done.
// When its only waiter is served, the partition of "busy" is removed. The next
// waiter puts it back at the end of the map, where the iterator that picks the
// next partition finds it again. The iterator never wraps around to "quiet".
import * as Effect from "effect/Effect"
import * as PartitionedSemaphore from "effect/PartitionedSemaphore"

const rounds = 1000

const turns = await Effect.runPromise(Effect.gen(function*() {
  const semaphore = yield* PartitionedSemaphore.make<string>({ permits: 1 })
  const turns: Array<string> = []

  const quiet = semaphore.withPermit("quiet")(Effect.sync(() => {
    turns.push("quiet")
  }))
  const busy = (left: number): Effect.Effect<void> =>
    semaphore.withPermit("busy")(Effect.gen(function*() {
      turns.push("busy")
      if (left > 1) {
        yield* Effect.forkDetach(busy(left - 1), { startImmediately: true })
      }
    }))

  yield* semaphore.take("holder", 1)
  for (const effect of [quiet, quiet, busy(rounds)]) {
    yield* Effect.forkDetach(effect, { startImmediately: true })
  }
  yield* semaphore.release(1)
  while (turns.length < rounds + 2) {
    yield* Effect.sleep(1)
  }
  return turns
}))

const between = turns.lastIndexOf("quiet") - turns.indexOf("busy")
console.log(`${turns.slice(0, 6).join(", ")}, ...`)
console.log(`"busy" had ${between} turns while a fiber of "quiet" waited; round-robin allows 1`)
process.exitCode = between > 1 ? 1 : 0
