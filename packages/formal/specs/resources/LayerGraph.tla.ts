// @mutant internal/effect.ts :: for (let i = arr.length - 1; i >= 0; i--) { => for (let i = 0; i < arr.length; i++) {
// @mutant Layer.ts :: if (--entry.observers > 0) return internalEffect.void => entry.observers--
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import { World } from "../../src/World.ts"

type Phase = "new" | "open" | "released"

const One = Context.Service<"One", number>("One")
const Two = Context.Service<"Two", number>("Two")
const Three = Context.Service<"Three", number>("Three")
const Four = Context.Service<"Four", number>("Four")

// Four uses Two and Three, which both use One. Every acquisition and every release takes a turn.
const world = new World()
const model = {
  phase: { 1: "new", 2: "new", 3: "new", 4: "new" } as Record<number, Phase>,
  failing: 0,
  fiber: undefined as Fiber.Fiber<never, number> | undefined,
  interrupted: false,
  failed: false
}
let isExact = true

const resource = Effect.fnUntraced(function*<R>(
  id: number,
  needs: Effect.Effect<ReadonlyArray<number>, never, R>,
  given: ReadonlyArray<number>
) {
  const services = yield* needs
  yield* Effect.yieldNow
  isExact = isExact && services.join() === given.join() && given.every((need) => model.phase[need] === "open")
  if (model.failing === id) {
    model.failed = true
    return yield* Effect.fail(id)
  }
  return yield* Effect.acquireRelease(
    Effect.sync(() => {
      isExact = isExact && model.phase[id] === "new"
      model.phase = { ...model.phase, [id]: "open" }
      return id
    }),
    () =>
      Effect.andThen(
        Effect.yieldNow,
        Effect.sync(() => {
          isExact = isExact && model.phase[id] === "open" && given.every((need) => model.phase[need] === "open")
          model.phase = { ...model.phase, [id]: "released" }
        })
      )
  )
})

const one = Layer.effect(One, resource(1, Effect.succeed([]), []))
const two = Layer.effect(Two, resource(2, Effect.all([One]), [1])).pipe(Layer.provide(one))
const three = Layer.effect(Three, resource(3, Effect.all([One]), [1])).pipe(Layer.provideMerge(one))
const four = Layer.effect(Four, resource(4, Effect.all([One, Two, Three]), [1, 2, 3])).pipe(
  Layer.provide(Layer.merge(two, three))
)

/** @fair */
export const launch = () => {
  if (model.fiber === undefined) model.fiber = world.fork(Layer.launch(four))
}

export const failing = (layer: 1 | 2 | 3 | 4) => {
  if (model.fiber === undefined) model.failing = layer
}

export const interrupt = () => {
  if (model.fiber === undefined || model.interrupted) return
  model.interrupted = true
  model.fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** Every layer is opened once, with the services it needs, and released before them. */
export const isInOrder = () => isExact

const all = (phase: Phase) => [1, 2, 3, 4].every((id) => model.phase[id] === phase)

const hasEnded = () => model.fiber?.pollUnsafe() !== undefined

/** After `launch` ends nothing is open. */
export const isReleased = () => !hasEnded() || [1, 2, 3, 4].every((id) => model.phase[id] !== "open")

/** Only a failure or an interruption ends `launch`. */
export const isKept = () => !hasEnded() || model.interrupted || model.failing !== 0

/**
 * Every layer opens, or `launch` ends. An interruption always ends it.
 *
 * @eventuallyAlways
 */
export const settles = () => hasEnded() || (all("open") && !model.interrupted)

/** @refines ./LayerGraphFour.tla */
export const refinesLayerGraph = () => ({ phase: model.phase, ending: model.interrupted || model.failed })
