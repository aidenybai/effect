// `tla runtime-slow-failure.tla.ts -noTE -strictThrows` takes about 30 s to report the error of the law. It
// should take about 2 s, as it does when the last line doesn't throw: tla-ts seems to run the failing
// call again in a much slower way.
import * as Effect from "effect/Effect"

let isDone = false

export const law = (count: 1 | 2) => {
  if (isDone) return
  isDone = true
  let total = 0
  for (let index = 0; index < 2000 * count; index++) total += Effect.runSync(Effect.succeed(1))
  if (total !== 2000) throw new Error("wrong")
}
