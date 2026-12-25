// @mutant RequestResolver.ts :: cached.entry.uninterruptible = true => void 0
// @mutant RequestResolver.ts :: cached.pending.push(entry) => void 0
// @mutant RequestResolver.ts :: cached.exit = exit as any => void 0
// @mutant RequestResolver.ts :: if (Exit.hasInterrupts(exit)) { => if (false) {
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Request from "effect/Request"
import * as RequestResolver from "effect/RequestResolver"
import { World } from "../../src/World.ts"
import { make } from "./make.ts"

// Three callers with equal requests, whose resolver has a cache and waits for the model.
class Get extends Request.Class<{ readonly id: number }, number, string> {}

const world = new World()
const callers: Array<Fiber.Fiber<number, string>> = []
const runs: Array<{ readonly entries: ReadonlyArray<Request.Entry<Get>>; readonly end: () => void }> = []
let answers: Array<"none" | "succeeds" | "fails"> = ["none", "none", "none"]
let interrupted = [false, false, false]
/** The answered run when each caller came, or -1. */
let known: Array<number> = []

const resolver = make(
  world,
  RequestResolver.withCache(
    RequestResolver.make<Get>((entries) =>
      Effect.callback<void>((resume) => {
        runs.push({ entries, end: () => resume(Effect.void) })
      })
    ),
    { capacity: 2 }
  )
)

/** @fair */
export const ask = () => {
  if (callers.length === 3) return
  known = [...known, answers.findIndex((answer) => answer !== "none")]
  callers.push(world.fork(Effect.request(new Get({ id: 7 }), resolver)))
}

const end = (run: number, answer: "succeeds" | "fails") => {
  if (run >= runs.length || answers[run] !== "none") return
  answers = answers.map((other, index) => index === run ? answer : other)
  for (const entry of runs[run].entries) {
    entry.completeUnsafe(answer === "succeeds" ? Exit.succeed(run) : Exit.fail(`${run}`))
  }
  runs[run].end()
}

/** @fair */
export const succeed = (run: 0 | 1 | 2) => {
  end(run, "succeeds")
}

export const fail = (run: 0 | 1 | 2) => {
  end(run, "fails")
}

export const interrupt = (id: 0 | 1 | 2) => {
  if (id >= callers.length || callers[id].pollUnsafe() !== undefined) return
  interrupted = interrupted.map((other, index) => other || index === id)
  callers[id].interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** Only an interrupted caller is interrupted, and the others get the answer of the first run that ends. */
export const isAnswered = () => {
  const answer = answers.findIndex((answer) => answer !== "none")
  return callers.every((fiber, id) => {
    const exit = fiber.pollUnsafe()
    if (exit === undefined || interrupted[id]) return true
    if (answer === -1) return false
    return answers[answer] === "succeeds"
      ? exit._tag === "Success" && exit.value === answer
      : exit._tag === "Failure" && exit.cause.reasons[0]._tag === "Fail" && exit.cause.reasons[0].error === `${answer}`
  })
}

/** The equal requests share one run, whoever leaves, and a cached answer comes at once. */
export const runsOnce = () =>
  runs.length <= 1 && runs.every((run) => run.entries.length === 1) &&
  known.every((run, id) => run === -1 || callers[id].pollUnsafe() !== undefined)

/** @eventually */
export const finishes = () =>
  callers.length === 3 && world.tasks.length === 0 && callers.every((fiber) => fiber.pollUnsafe() !== undefined)
