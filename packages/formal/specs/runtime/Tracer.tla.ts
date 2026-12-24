// @mutant internal/effect.ts :: span.end(timingEnabled ? clock.currentTimeNanosUnsafe() : bigint0, exit) => void 0
import * as Effect from "effect/Effect"
import type * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Option from "effect/Option"
import * as Tracer from "effect/Tracer"
import { World } from "../../src/World.ts"

interface Recorded {
  readonly name: string
  readonly span: Tracer.NativeSpan
  readonly parent: string
}

const world = new World()
let isFailing!: boolean
let spans: ReadonlyArray<Recorded> = []
let ends: ReadonlyArray<string> = []
let exits: ReadonlyArray<Exit.Exit<unknown, unknown>> = []
let fiber: Fiber.Fiber<void, string> | undefined
let isInterrupted = false

const tracer = Tracer.make({
  span: (options) => {
    const span = new Tracer.NativeSpan(options)
    const parent = Option.getOrUndefined(options.parent)
    spans = [...spans, {
      name: options.name,
      span,
      parent: parent !== undefined && parent._tag === "Span" ? parent.name : "none"
    }]
    const end = span.end.bind(span)
    span.end = (time, exit) => {
      ends = [...ends, options.name]
      exits = [...exits, exit]
      end(time, exit)
    }
    return span
  }
})

const main = Effect.gen(function*() {
  const child = yield* Effect.forkChild(Effect.withSpan(Effect.yieldNow, "child"))
  yield* Effect.withSpan(Effect.yieldNow, "inner")
  yield* Effect.exit(Effect.callback<void>((resume) => Effect.sync(child.addObserver(() => resume(Effect.void)))))
  if (isFailing) return yield* Effect.fail("failed")
}).pipe(
  Effect.withSpan("outer", { root: true }),
  Effect.provideService(Tracer.Tracer, tracer)
)

/** @fair */
export const start = () => {
  if (fiber === undefined) fiber = world.fork(main)
}

export const interrupt = () => {
  if (fiber === undefined || isInterrupted || fiber.pollUnsafe() !== undefined) return
  isInterrupted = true
  fiber.interruptUnsafe()
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

const countEnds = (name: string) => ends.filter((other) => other === name).length

/** A span ends at most once. */
export const endsOnce = () => spans.every(({ name }) => countEnds(name) <= 1)

/** Every span has ended with the fiber, the outer one last. */
export const endsAll = () =>
  fiber?.pollUnsafe() === undefined ||
  (spans.every(({ name }) => countEnds(name) === 1) && ends.indexOf("inner") <= ends.indexOf("outer"))

/** The spans in the effect of a span have it as their parent, in a child fiber too. */
export const nests = () => spans.every(({ name, parent }) => parent === (name === "outer" ? "none" : "outer"))

/** The outer span gets the exit of the effect. */
export const endsWithExit = () => {
  const index = ends.indexOf("outer")
  if (index === -1) return true
  const exit = exits[index]
  return isInterrupted || (exit._tag === "Failure") === isFailing
}

const isStarted = () => fiber !== undefined

/** @eventually */
export const returns = () => isStarted() && fiber!.pollUnsafe() !== undefined
