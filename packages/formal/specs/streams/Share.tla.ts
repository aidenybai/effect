// @mutant internal/rcRef.ts :: state.refCount++ => state.refCount = 1
// Stream.share with two consumers that start, and can be interrupted, at any time.
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { source } from "./support.ts"

type Status = "idle" | "running" | "succeeded" | "interrupted"

const world = new World()
let runs = 0
let open: ReadonlySet<number> = new Set()
let out: Array<Array<readonly [number, number]>> = [[], []]
let fibers: Array<Fiber.Fiber<void> | undefined> = [undefined, undefined]
let over = false
let interrupted = false

const upstream = Stream.unwrap(Effect.map(
  Effect.acquireRelease(
    Effect.sync(() => {
      runs++
      over = false
      open = new Set([...open, runs])
      return runs
    }),
    (run) =>
      Effect.sync(() => {
        open = new Set([...open].filter((other) => other !== run))
      })
  ),
  (run) =>
    source<readonly [number, number]>([[[run, 1]], [[run, 2]]], {
      end: Effect.suspend(() => {
        over = true
        return Cause.done()
      })
    })
))

// The upstream runs on the scheduler of the fiber that makes it, so not world.sync.
let shared: Stream.Stream<readonly [number, number]> = Stream.empty
world.fork(Effect.provideService(
  Effect.map(Stream.share(upstream, { capacity: 1 }), (stream) => {
    shared = stream
  }),
  Scope.Scope,
  Scope.makeUnsafe()
))

/** @fair */
export const start = (consumer: 0 | 1) => {
  if (fibers[consumer] !== undefined) return
  const fiber = world.fork(Stream.runForEach(shared, (element) =>
    Effect.sync(() => {
      out = out.map((seen, index) => index === consumer ? [...seen, element] : seen)
    })))
  fibers = fibers.map((other, index) => index === consumer ? fiber : other)
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

export const interrupt = () => {
  const fiber = fibers[0]
  if (fiber === undefined || interrupted || fiber.pollUnsafe() !== undefined) return
  interrupted = true
  fiber.interruptUnsafe()
}

const status = (fiber: Fiber.Fiber<void> | undefined): Status => {
  if (fiber === undefined) return "idle"
  const exit = fiber.pollUnsafe()
  if (exit === undefined) return "running"
  return exit._tag === "Success" ? "succeeded" : "interrupted"
}

export const failsOnlyWhenInterrupted = () =>
  fibers.every((fiber, index) => status(fiber) !== "interrupted" || (index === 0 && interrupted))

/** @eventually */
export const finishes = () => fibers.every((fiber) => fiber?.pollUnsafe() !== undefined)

/** @refines ./Share.tla */
export const refinesShare = () => ({ status: fibers.map(status), out, runs, open, over })
