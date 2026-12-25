// @mutant RequestResolver.ts :: requests.size < size => requests.size <= size
// @mutant internal/request.ts :: if (!batch.entries.delete(entry)) return => return
// @mutant internal/request.ts :: for (const entry of batch.entrySet) { => for (const entry of []) {
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Request from "effect/Request"
import * as RequestResolver from "effect/RequestResolver"
import { World } from "../../src/World.ts"

// Three callers of one resolver, which takes two requests at a time and then waits for the model. One is interrupted.
class GetNumber extends Request.Class<{ readonly id: number }, number, string> {}

const world = new World()
const callers: Array<Fiber.Fiber<number, string>> = []
const runs: Array<{ readonly entries: ReadonlyArray<Request.Entry<GetNumber>>; readonly end: () => void }> = []
let ended = [false, false, false]
let interrupted = [false, false, false]
let completed = false

const resolver = RequestResolver.batchN(
  RequestResolver.make<GetNumber>((entries) =>
    Effect.callback<void>((resume) => {
      runs.push({ entries, end: () => resume(Effect.void) })
    })
  ),
  2
)

const set = (list: Array<boolean>, index: number) => list.map((value, other) => value || other === index)

/** @fair */
export const ask = () => {
  if (callers.length < 3) callers.push(world.fork(Effect.request(new GetNumber({ id: callers.length }), resolver)))
}

/** The resolver completes the first request, or forgets it like the others. */
export const complete = () => {
  const run = runs.findIndex((run) => run.entries.some((entry) => entry.request.id === 0))
  if (run === -1 || ended[run] || completed) return
  completed = true
  runs[run].entries.find((entry) => entry.request.id === 0)!.completeUnsafe(Exit.succeed(10))
}

/** @fair */
export const end = (run: 0 | 1 | 2) => {
  if (run >= runs.length || ended[run]) return
  ended = set(ended, run)
  runs[run].end()
}

export const interrupt = (id: 0 | 1 | 2) => {
  if (interrupted.includes(true) || id >= callers.length || callers[id].pollUnsafe() !== undefined) return
  interrupted = set(interrupted, id)
  callers[id].interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

const isWaiting = (id: number) => callers[id].pollUnsafe() === undefined

/** Every caller gets the answer to its request, a defect if the resolver forgot it, or its interruption. */
export const isAnswered = () =>
  callers.every((fiber, id) => {
    const exit = fiber.pollUnsafe()
    if (exit === undefined) return true
    if (interrupted[id]) {
      return exit._tag === "Failure" && exit.cause.reasons.every((reason) => reason._tag === "Interrupt")
    }
    return id === 0 && completed
      ? exit._tag === "Success" && exit.value === 10
      : exit._tag === "Failure" && exit.cause.reasons[0]._tag === "Die"
  })

export const isLimited = () => runs.every((run) => run.entries.length === 1 || run.entries.length === 2)

/** @eventually */
export const finishes = () =>
  callers.length === 3 && world.tasks.length === 0 && callers.every((fiber) => fiber.pollUnsafe() !== undefined)

/** @refines ./RequestBatch.tla */
export const refinesRequestBatch = () => {
  const sent = runs.map((run) => run.entries.map((entry) => entry.request.id))
  // Whoever waits and wasn't sent is in the open batch, because the requests share one key.
  const open = callers.flatMap((_, id) => isWaiting(id) && !sent.some((ids) => ids.includes(id)) ? [id] : [])
  const batches = [0, 1, 2]
  return {
    status: {
      ...batches.map((id) =>
        id >= callers.length ? "new" : isWaiting(id) ? "waiting" : interrupted[id] ? "interrupted" : "answered"
      )
    },
    phase: {
      ...batches.map((batch) =>
        batch < sent.length
          ? ended[batch] ? "done" : "running"
          : batch === sent.length && open.length > 0
          ? "open"
          : "new"
      )
    },
    members: {
      ...batches.map((batch) => new Set(batch < sent.length ? sent[batch] : batch === sent.length ? open : []))
    }
  }
}
