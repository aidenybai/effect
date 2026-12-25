import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import { World } from "../../src/World.ts"
import { make } from "./make.ts"

type Phase = "new" | "running" | "done" | "interrupted"
type Finish = (outcome: "succeed" | "fail") => void

/** What Cache and ScopedCache have in common for one key. */
interface Shared {
  /** How each caller asks for the key. */
  readonly calls: ReadonlyArray<Effect.Effect<unknown, number>>
  readonly invalidate: Effect.Effect<unknown>
  /** The fiber of the lookup in the cache. */
  readonly current: () => Fiber.Fiber<unknown, unknown> | undefined
}

/** Callers of one key, whose lookups wait for `finish`. */
export const makeLookupModel = (options: {
  readonly callers: number
  /** How many callers may be interrupted. */
  readonly interruptions: number
  readonly make: (lookup: Effect.Effect<number, number>, world: World) => Effect.Effect<Shared>
}) => {
  const world = new World()
  const lookupFibers: Array<Fiber.Fiber<unknown, unknown>> = []
  const model = {
    world,
    phase: Array.from({ length: options.callers }, () => "new" as Phase),
    failed: Array.from({ length: options.callers }, () => false),
    finishers: Array.from({ length: options.callers }, () => undefined as Finish | undefined),
    callers: [] as Array<Fiber.Fiber<unknown, number>>,
    /** How many lookups were started. */
    started: 0,
    /** The lookup that each caller waits for. */
    joined: [] as Array<number>,
    interrupted: Array.from({ length: options.callers }, () => false),
    /** How many lookups were started when the key was last invalidated. */
    invalid: 0,
    /** The value of `invalid` when each caller came. */
    invalidBefore: [] as Array<number>
  }

  const setPhase = (lookup: number, phase: Phase) => {
    model.phase = model.phase.map((other, index) => index === lookup ? phase : other)
  }

  const lookup = Effect.suspend(() => {
    const id = lookupFibers.length
    lookupFibers.push(Fiber.getCurrent()!)
    model.started++
    setPhase(id, "running")
    return Effect.onInterrupt(
      Effect.callback<number, number>((resume) => {
        model.finishers[id] = (outcome) => {
          setPhase(id, "done")
          model.failed = model.failed.map((failed, index) => index === id ? outcome === "fail" : failed)
          resume(outcome === "fail" ? Effect.fail(id) : Effect.succeed(id))
        }
      }),
      // A cleanup that takes a turn, so that others can come while it runs.
      () => {
        setPhase(id, "interrupted")
        return Effect.yieldNow
      }
    )
  })

  const shared = make(world, options.make(lookup, world))

  const current = () => {
    const fiber = shared.current()
    return fiber === undefined ? -1 : lookupFibers.indexOf(fiber)
  }

  const isSettled = () => world.tasks.length === 0 && model.callers.every((fiber) => fiber.pollUnsafe() !== undefined)

  return Object.assign(model, {
    call() {
      const caller = model.callers.length
      if (caller === options.callers) return
      model.invalidBefore = [...model.invalidBefore, model.invalid]
      model.callers.push(world.fork(shared.calls[caller]))
      model.joined = [...model.joined, current()]
    },
    finish(id: number, outcome: "succeed" | "fail") {
      const finisher = model.finishers[id]
      model.finishers[id] = undefined
      if (model.phase[id] === "running") finisher?.(outcome)
    },
    interrupt(caller: number) {
      if (caller >= model.callers.length || model.callers[caller].pollUnsafe() !== undefined) return
      if (model.interrupted[caller]) return
      if (model.interrupted.filter((interrupted) => interrupted).length === options.interruptions) return
      model.interrupted = model.interrupted.map((other, index) => other || index === caller)
      model.callers[caller].interruptUnsafe()
    },
    invalidate() {
      model.invalid = model.started
      world.fork(shared.invalidate)
    },

    current,
    isSettled,
    isFinished: () => model.callers.length === options.callers && isSettled(),

    /** Every caller gets the answer of the lookup it joined, unless it was interrupted itself. */
    isAnswered: () =>
      model.callers.every((fiber, caller) => {
        const exit = fiber.pollUnsafe()
        if (exit === undefined || model.interrupted[caller]) return true
        const id = model.joined[caller]
        if (id === -1) return exit._tag === "Success"
        if (model.failed[id]) return exit._tag === "Failure" && (exit.cause.reasons[0] as any).error === id
        return exit._tag === "Success" &&
          (typeof exit.value === "number" ? exit.value : (exit.value as any).value) === id
      }),

    /** Who comes after an invalidation never gets an answer from before it. */
    isFresh: () => model.joined.every((id, caller) => id === -1 || id >= model.invalidBefore[caller]),

    /** The variables of `CacheLookup.tla`. */
    view: () => ({
      phase: { ...model.phase },
      waits: {
        ...model.phase.map((phase, id) =>
          new Set(
            model.joined.flatMap((joined, caller) =>
              phase === "running" && joined === id && model.callers[caller].pollUnsafe() === undefined ? [caller] : []
            )
          )
        )
      },
      current: new Set(current() === -1 ? [] : [current()])
    })
  })
}
