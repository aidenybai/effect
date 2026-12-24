// Two fibers wait at a latch, with at most three operations on the latch and one
// interruption.
// @mutant internal/effect.ts :: this.scheduled.push(this.waiters[i]) => void 0
// @mutant internal/effect.ts :: this.flushScheduled() => void 0
// @mutant internal/effect.ts :: this.scheduled = this.waiters => this.scheduled = []
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Latch from "effect/Latch"
import { World } from "../../src/World.ts"

const world = new World()
const latch = Latch.makeUnsafe()
let fibers: Array<{ readonly id: number; readonly fiber: Fiber.Fiber<void> }> = []
let since: Array<number> = []
let waking: Array<number> = []
let passed: Array<number> = []
let calls = 0
let operations = 0
let interrupts = 0
let isWrong = false

const settle = () => {
  fibers = fibers.filter(({ fiber }) => fiber.pollUnsafe() === undefined)
  waking = waking.filter((id) => fibers.some((other) => other.id === id))
}

/** Runs a call that says whether it changed something, and compares that with the state before. */
const call = (effect: Effect.Effect<boolean>, isEffective: boolean) => {
  world.fork(Effect.map(effect, (answer) => {
    if (answer !== isEffective) isWrong = true
  }))
}

const letGo = () => {
  calls++
  waking = fibers.map(({ id }) => id)
}

export const wait = () => {
  if (since.length === 2) return
  since = [...since, calls]
  const id = since.length
  const fiber = world.fork(latch.whenOpen(Effect.sync(() => {
    passed = [...passed, id]
  })))
  fibers = [...fibers, { id, fiber }]
  settle()
}

export const open = () => {
  if (operations === 3) return
  operations++
  const isClosed = !latch.isOpen()
  if (isClosed) letGo()
  call(latch.open, isClosed)
}

export const release = () => {
  if (operations === 3) return
  operations++
  const isClosed = !latch.isOpen()
  if (isClosed) letGo()
  call(latch.release, isClosed)
}

export const openUnsafe = () => {
  if (operations === 3) return
  operations++
  const isClosed = !latch.isOpen()
  if (isClosed) letGo()
  if (latch.openUnsafe() !== isClosed) isWrong = true
  settle()
}

export const close = () => {
  if (operations === 3) return
  operations++
  call(latch.close, latch.isOpen())
}

export const interrupt = (index: 0 | 1) => {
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

export const answersAreRight = () => !isWrong

const everyoneWent = () => waking.length === 0

/** @leadsTo everyoneWent */
export const someoneWasLetGo = () => waking.length > 0

/** @refines ./Latch.tla */
export const refinesLatch = () => ({
  isOpen: latch.isOpen(),
  waiting: new Set(fibers.map(({ id }) => id).filter((id) => !waking.includes(id))),
  waking: new Set(waking),
  passed: new Set(passed),
  calls,
  since
})
