// Three updates in any order, with one interruption. The value is the list of
// the updates that went into it.
// @mutant SynchronizedRef.ts :: self.semaphore = Semaphore.makeUnsafe(1) => self.semaphore = Semaphore.makeUnsafe(2)
// @mutant SynchronizedRef.ts :: return Effect.map(pf(value), => return Effect.map((self.backing.ref.current = [] as any, pf(value)),
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Option from "effect/Option"
import * as SynchronizedRef from "effect/SynchronizedRef"
import { World } from "../../src/World.ts"

const world = new World()
const ref = SynchronizedRef.makeUnsafe<ReadonlyArray<number>>([])
let fibers: Array<{ readonly id: number; readonly fiber: Fiber.Fiber<unknown, string> }> = []
let arrived = 0
let running = 0
let saw: Array<ReadonlyArray<number>> = [[], [], []]
let succeeded: Array<number> = []
let dropped: Array<number> = []
let interrupts = 0

const settle = () => {
  for (const { fiber, id } of fibers) {
    const exit = fiber.pollUnsafe()
    if (exit === undefined) continue
    if (running === id) running = 0
    if (exit._tag === "Success" && exit.value !== "unchanged") succeeded = succeeded.concat(id)
    else dropped = dropped.concat(id)
  }
  fibers = fibers.filter(({ fiber }) => fiber.pollUnsafe() === undefined)
}

const start = (update: (id: number) => Effect.Effect<unknown, string>) => {
  if (arrived === 3) return
  const id = ++arrived
  fibers = [...fibers, { id, fiber: world.fork(update(id)) }]
  settle()
}

const read = (id: number, value: ReadonlyArray<number>) => {
  saw = saw.map((other, index) => index === id - 1 ? value : other)
}

const slowly = <A, E>(id: number, value: ReadonlyArray<number>, result: Effect.Effect<A, E>) => {
  running = id
  read(id, value)
  return Effect.andThen(Effect.yieldNow, result)
}

export const update = () =>
  start((id) =>
    SynchronizedRef.update(ref, (value) => {
      read(id, value)
      return [...value, id]
    })
  )

export const updateEffect = () =>
  start((id) => SynchronizedRef.updateEffect(ref, (value) => slowly(id, value, Effect.succeed([...value, id]))))

export const failingUpdate = () =>
  start((id) => SynchronizedRef.modifyEffect(ref, (value) => slowly(id, value, Effect.fail("failed"))))

export const updateNothing = () =>
  start((id) =>
    Effect.as(
      SynchronizedRef.updateSomeEffect(ref, (value) => slowly(id, value, Effect.succeed(Option.none()))),
      "unchanged"
    )
  )

export const interrupt = (index: 0 | 1 | 2) => {
  if (interrupts > 0 || index >= fibers.length) return
  interrupts++
  fibers[index].fiber.interruptUnsafe()
  settle()
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
  settle()
}

export const keepsTheOrder = () => SynchronizedRef.getUnsafe(ref).join() === succeeded.join()

const isServed = () => fibers.length === 0

/** @leadsTo isServed */
export const someoneWaits = () => !isServed()

/** @refines ./SynchronizedRef.tla */
export const refinesSynchronizedRef = () => ({
  value: new Set(SynchronizedRef.getUnsafe(ref)),
  running,
  saw: saw.map((value) => new Set(value)),
  waiting: new Set(fibers.map(({ id }) => id).filter((id) => id !== running)),
  succeeded: new Set(succeeded),
  dropped: new Set(dropped)
})
