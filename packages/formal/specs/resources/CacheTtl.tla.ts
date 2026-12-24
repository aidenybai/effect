// @mutant Cache.ts :: if (!hasExpired(oentry.value, fiber)) { => if (true) {
// @mutant Cache.ts :: skipCache = true => return
// @mutant Cache.ts :: entry.expiresAt = clock.currentTimeMillisUnsafe() + Duration.toMillis(ttl) => void 0
import * as Cache from "effect/Cache"
import * as Effect from "effect/Effect"
import * as MutableHashMap from "effect/MutableHashMap"
import { makeLookupModel } from "./LookupModel.ts"

// Answers stay for 10 ms, a failed lookup of the key isn't kept, and the clock moves in steps of 5.
const model = makeLookupModel({
  callers: 3,
  interruptions: 1,
  make: (lookup) =>
    Effect.map(
      Cache.makeWith((_: "key") => lookup, {
        capacity: 2,
        timeToLive: (exit) => exit._tag === "Success" ? 10 : 0
      }),
      (cache) => ({
        calls: [Cache.get(cache, "key"), Cache.get(cache, "key"), Cache.get(cache, "key")],
        invalidate: Cache.invalidate(cache, "key"),
        current: () => {
          const entry = MutableHashMap.get(cache.map, "key")
          return entry._tag === "Some" ? entry.value.fiber : undefined
        }
      })
    )
})
/** The answer that a caller gets when it comes now, or -1. */
let answer = -1
let answeredAt = 0
let isExact = true

/** @fair */
export const call = () => {
  if (model.callers.length === 3) return
  const started = model.started
  const isKept = answer !== -1 && model.world.now < answeredAt + 10
  const isRunning = model.phase.includes("running")
  model.call()
  // A caller starts a lookup only when no answer is kept and no lookup runs.
  isExact = isExact && (model.started === started) === (isKept || isRunning)
}

const finishWith = (lookup: number, outcome: "succeed" | "fail") => {
  if (model.phase[lookup] !== "running") return
  model.finish(lookup, outcome)
  if (outcome === "fail") return
  answer = lookup
  answeredAt = model.world.now
}

/** @fair */
export const finish = (lookup: 0 | 1 | 2) => {
  finishWith(lookup, "succeed")
}

export const fail = (lookup: 0 | 1 | 2) => {
  finishWith(lookup, "fail")
}

export const interrupt = (caller: 0 | 1 | 2) => {
  model.interrupt(caller)
}

export const pass = () => {
  if (model.world.now < 20) model.world.now += 5
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  model.world.runTask(index)
}

export const isAnswered = () => model.isAnswered()

/** The lookup runs again exactly when its last answer is 10 ms old. */
export const isKeptFor10 = () => isExact

/** @eventually */
export const finishes = () => model.isFinished()
