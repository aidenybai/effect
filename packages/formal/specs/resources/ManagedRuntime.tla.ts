// @mutant ManagedRuntime.ts :: (self as Mutable<ManagedRuntime<R, ER>>).contextEffect = Effect.die("ManagedRuntime disposed") => void 0
// @mutant ManagedRuntime.ts :: if (disposingFibers.has(fiber)) return => return
// @mutant ManagedRuntime.ts :: if (!buildFiber) { => if (true) {
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as ManagedRuntime from "effect/ManagedRuntime"
import { World } from "../../src/World.ts"

type LayerPhase = "new" | "building" | "built" | "failed" | "released"
type RunPhase = "new" | "waiting" | "running" | "done" | "failed"

const Resource = Context.Service<number>("Resource")

const replace = <A>(array: ReadonlyArray<A>, index: number, value: A): Array<A> =>
  array.map((other, position) => position === index ? value : other)

// Three effects run on one runtime, whose layer takes a turn to build and one to release.
//
// No fiber yields between two operations here. If the disposal does, a build that ends meanwhile makes the runtime
// usable again: see repros/bugs/resources-managedruntime-runs-after-dispose.ts.
const world = new World()
const model = {
  layer: "new" as LayerPhase,
  fails: false,
  run: ["new", "new", "new"] as Array<RunPhase>,
  fibers: [] as Array<Fiber.Fiber<void, string>>,
  finishers: [undefined, undefined, undefined] as Array<(() => void) | undefined>,
  disposal: undefined as Fiber.Fiber<void> | undefined,
  interrupted: false
}
let isExact = true

const setRun = (id: number, phase: RunPhase) => {
  model.run = replace(model.run, id, phase)
}

const layer = Layer.effect(
  Resource,
  Effect.suspend(() => {
    isExact = isExact && model.layer === "new"
    model.layer = "building"
    return Effect.onExit(
      Effect.andThen(
        Effect.yieldNow,
        Effect.suspend(() =>
          model.fails ? Effect.fail("failed") : Effect.acquireRelease(
            Effect.sync(() => {
              model.layer = "built"
              return 1
            }),
            () =>
              Effect.andThen(
                Effect.yieldNow,
                Effect.sync(() => {
                  isExact = isExact && model.layer === "built"
                  model.layer = "released"
                })
              )
          )
        )
      ),
      (exit) =>
        Effect.sync(() => {
          if (exit._tag === "Failure") model.layer = "failed"
        })
    )
  })
)
const runtime = ManagedRuntime.make(layer)

/** @fair */
export const run = () => {
  const id = model.fibers.length
  if (id === 3) return
  const body = Effect.flatMap(Resource, () =>
    Effect.suspend(() => {
      setRun(id, "running")
      return Effect.onInterrupt(
        Effect.callback<void>((resume) => {
          model.finishers[id] = () => {
            setRun(id, "done")
            resume(Effect.void)
          }
        }),
        // The layer has to stay open for a cleanup that takes a turn.
        () =>
          Effect.andThen(
            Effect.yieldNow,
            Effect.sync(() => {
              setRun(id, "failed")
            })
          )
      )
    }))
  const fiber = runtime.runFork(body, { scheduler: world.scheduler })
  model.fibers.push(fiber)
}

/** @fair */
export const finish = (id: 0 | 1 | 2) => {
  const finisher = model.finishers[id]
  model.finishers[id] = undefined
  if (model.run[id] === "running") finisher?.()
}

export const fails = () => {
  if (model.fibers.length === 0) model.fails = true
}

export const interrupt = (id: 0 | 1 | 2) => {
  if (model.interrupted || id >= model.fibers.length || model.fibers[id].pollUnsafe() !== undefined) return
  model.interrupted = true
  model.finishers[id] = undefined
  model.fibers[id].interruptUnsafe()
}

export const dispose = () => {
  if (model.disposal !== undefined) return
  model.finishers = [undefined, undefined, undefined]
  model.disposal = world.fork(runtime.disposeEffect)
}

/** @fair */
export const runTask = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** The layer is built once and released once. */
export const isBuiltOnce = () => isExact

/** Only a failed layer, an interruption or the disposal ends a run early. */
export const isServed = () =>
  model.fails || model.interrupted || model.disposal !== undefined ||
  model.fibers.every((fiber) => fiber.pollUnsafe()?._tag !== "Failure")

/** After the disposal nothing is open, and every run has ended. */
export const isDisposed = () =>
  model.disposal?.pollUnsafe() === undefined ||
  (model.layer !== "built" && model.layer !== "building" &&
    model.fibers.every((fiber) => fiber.pollUnsafe() !== undefined))

/** @eventually */
export const finishes = () =>
  model.fibers.length === 3 && model.fibers.every((fiber) => fiber.pollUnsafe() !== undefined)

/** @eventuallyAlways */
export const disposalEnds = () => model.disposal === undefined || model.disposal.pollUnsafe()?._tag === "Success"

/** @refines ./ManagedRuntime.tla */
export const refinesManagedRuntime = () => ({
  layer: model.layer,
  run: {
    ...model.run.map((phase, id) => {
      if (id >= model.fibers.length || phase !== "new") return phase
      return model.fibers[id].pollUnsafe() === undefined ? "waiting" : "failed"
    })
  },
  disposed: model.disposal !== undefined
})
