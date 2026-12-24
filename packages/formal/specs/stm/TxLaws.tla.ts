// @mutant TxSemaphore.ts :: return newPermits > self.capacity ? self.capacity : newPermits => return newPermits
// @mutant TxQueue.ts :: rejected.push(value) => rejected.unshift(value)
// @mutant TxQueue.ts :: yield* Effect.ignoreCause(clear(self)) => yield* Effect.void
import * as Cause from "effect/Cause"
import type * as Effect from "effect/Effect"
import * as Semaphore from "effect/Semaphore"
import * as TxQueue from "effect/TxQueue"
import * as TxSemaphore from "effect/TxSemaphore"
import { check, World } from "../../src/World.ts"

const world = new World()

/** What an effect does right now: it returns, dies, fails or waits. One that waits is interrupted. */
const observe = (effect: Effect.Effect<unknown, unknown>): string => {
  const fiber = world.fork(effect)
  const exit = fiber.pollUnsafe()
  if (exit === undefined) {
    fiber.interruptUnsafe()
    world.runBatch()
    return "waits"
  }
  if (exit._tag === "Success") return JSON.stringify(exit.value) ?? "returns"
  return exit.cause.reasons.map((reason) => reason._tag === "Fail" ? JSON.stringify(reason.error) : reason._tag).join()
}
const same = (name: string, effect: Effect.Effect<unknown, unknown>, expected: string) => {
  const found = observe(effect)
  check(found === expected, `${name}: ${found} instead of ${expected}`)
}

/** With `taken` of `capacity` permits taken, each operation leaves the permits that its documentation says. */
export const countsPermits = (capacity: 0 | 1 | 2 | 3, taken: 0 | 1 | 2 | 3, n: -1 | 0 | 1 | 2 | 3 | 4) => {
  if (taken > capacity) return
  const free = capacity - taken
  const leaves = (
    name: string,
    operation: (semaphore: TxSemaphore.TxSemaphore) => Effect.Effect<unknown>,
    answer: string,
    left: number
  ) => {
    const semaphore = world.sync(TxSemaphore.make(capacity))
    if (taken > 0) world.sync(TxSemaphore.acquireN(semaphore, taken))
    same(name, operation(semaphore), answer)
    same(`${name} leaves`, TxSemaphore.available(semaphore), `${left}`)
    same("capacity", TxSemaphore.capacity(semaphore), `${capacity}`)
  }
  leaves("acquire", TxSemaphore.acquire, free > 0 ? "returns" : "waits", Math.max(0, free - 1))
  leaves("tryAcquire", TxSemaphore.tryAcquire, `${free > 0}`, Math.max(0, free - 1))
  leaves("release", TxSemaphore.release, "returns", Math.min(capacity, free + 1))
  leaves(
    "withPermit",
    (semaphore) => TxSemaphore.withPermit(semaphore, TxSemaphore.available(semaphore)),
    free > 0 ? `${free - 1}` : "waits",
    free
  )

  const isEnough = free >= n
  leaves(
    "acquireN",
    (semaphore) => TxSemaphore.acquireN(semaphore, n),
    n <= 0 ? "Die" : isEnough ? "returns" : "waits",
    n > 0 && isEnough ? free - n : free
  )
  leaves(
    "tryAcquireN",
    (semaphore) => TxSemaphore.tryAcquireN(semaphore, n),
    n <= 0 ? "Die" : `${isEnough}`,
    n > 0 && isEnough ? free - n : free
  )
  leaves(
    "releaseN",
    (semaphore) => TxSemaphore.releaseN(semaphore, n),
    n <= 0 ? "Die" : "returns",
    Math.min(capacity, free + Math.max(0, n))
  )
  leaves(
    "withPermits",
    (semaphore) => TxSemaphore.withPermits(semaphore, n, TxSemaphore.available(semaphore)),
    n <= 0 ? "Die" : isEnough ? `${free - n}` : "waits",
    free
  )

  // Semaphore answers alike, while permits are free or not.
  const plain = Semaphore.makeUnsafe(capacity)
  if (taken > 0) world.sync(Semaphore.take(plain, taken))
  if (n > 0) {
    leaves(
      "take",
      (semaphore) => TxSemaphore.acquireN(semaphore, n),
      observe(Semaphore.take(plain, n)) === "waits" ? "waits" : "returns",
      isEnough ? free - n : free
    )
  }
}

/** `offerAll` returns, in order, what the queue refused, and evicts only from a sliding queue. */
export const offersMany = (
  strategy: "unbounded" | "dropping" | "sliding",
  capacity: 1 | 2 | 3,
  count: 0 | 1 | 2 | 3 | 4
) => {
  const make = { unbounded: TxQueue.unbounded, dropping: TxQueue.dropping, sliding: TxQueue.sliding }[strategy]
  const queue = world.sync(make<number, Cause.Done>(capacity))
  const all = Array.from({ length: count }, (_, index) => index)
  same(
    "offerAll",
    TxQueue.offerAll(queue, all),
    JSON.stringify(strategy === "dropping" ? all.slice(capacity) : all.slice(count))
  )
  const kept = strategy === "unbounded" ? all : strategy === "dropping" ? all.slice(0, capacity) : all.slice(-capacity)
  same("clear", TxQueue.clear(queue), JSON.stringify(kept))
  world.sync(TxQueue.end(queue))
  same("offerAll once closed", TxQueue.offerAll(queue, all), JSON.stringify(all))
}

const closers = {
  end: (queue: TxQueue.TxQueue<number, string | Cause.Done>) => TxQueue.end(queue),
  fail: (queue: TxQueue.TxQueue<number, string | Cause.Done>) => TxQueue.fail(queue, "failed"),
  failCause: (queue: TxQueue.TxQueue<number, string | Cause.Done>) => TxQueue.failCause(queue, Cause.fail("failed")),
  interrupt: (queue: TxQueue.TxQueue<number, string | Cause.Done>) => TxQueue.interrupt(queue),
  shutdown: (queue: TxQueue.TxQueue<number, string | Cause.Done>) => TxQueue.shutdown(queue)
}

/** Every way to close a queue, with and without messages in it, and closing it again. */
export const closes = (how: keyof typeof closers, count: 0 | 1 | 2, again: keyof typeof closers) => {
  const queue = world.sync(TxQueue.unbounded<number, string | Cause.Done>())
  world.sync(TxQueue.offerAll(queue, Array.from({ length: count }, (_, index) => index)))
  same("isOpen", TxQueue.isOpen(queue), "true")
  same("awaitCompletion", TxQueue.awaitCompletion(queue), "waits")
  same(how, closers[how](queue), "true")

  const isDraining = count > 0 && how !== "fail" && how !== "shutdown"
  same("isOpen", TxQueue.isOpen(queue), "false")
  same("isClosing", TxQueue.isClosing(queue), `${isDraining}`)
  same("isDone", TxQueue.isDone(queue), `${!isDraining}`)
  same("isShutdown", TxQueue.isShutdown(queue), `${!isDraining}`)
  same("awaitCompletion", TxQueue.awaitCompletion(queue), isDraining ? "waits" : "returns")
  same("offer", TxQueue.offer(queue, 9), "false")

  if (again !== "shutdown") {
    same(`${again} again`, closers[again](queue), "false")
    if (isDraining) same("takeAll", TxQueue.takeAll(queue), count === 1 ? "[0]" : "[0,1]")
  } else world.sync(closers.shutdown(queue))
  const reason = how === "end"
    ? JSON.stringify(Cause.Done())
    : how === "fail" || how === "failCause"
    ? "\"failed\""
    : "Interrupt"
  same("take", TxQueue.take(queue), reason)
  same("clear", TxQueue.clear(queue), how === "end" ? "[]" : reason)
  same("awaitCompletion", TxQueue.awaitCompletion(queue), "returns")
}

/** Each law makes its own values, and the ids of fibers that it uses up don't matter to the others. @view */
export const oneState = () => 0
