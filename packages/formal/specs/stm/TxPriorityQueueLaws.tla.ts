// @mutant TxPriorityQueue.ts :: for (; i < arr.length; i++) out[k++] = arr[i] => for (; i < arr.length - 1; i++) out[k++] = arr[i]
// @mutant TxPriorityQueue.ts :: lo = hi + 1 => lo = hi + 2
// @mutant TxPriorityQueue.ts :: ord(arr[mid], value) <= 0 => ord(arr[mid], value) < 0 || arr[mid] !== value
import type * as Effect from "effect/Effect"
import * as Option from "effect/Option"
import * as Order from "effect/Order"
import * as TxPriorityQueue from "effect/TxPriorityQueue"
import { check, World } from "../../src/World.ts"

type Digit = 0 | 1 | 2 | 3

const world = new World()
const same = (name: string, found: Effect.Effect<unknown>, expected: unknown) => {
  const value = JSON.stringify(world.sync(found))
  check(value === JSON.stringify(expected), `${name}: ${value} instead of ${JSON.stringify(expected)}`)
}
const sort = (elements: ReadonlyArray<number>) => elements.slice().sort((a, b) => a - b)
const make = (elements: ReadonlyArray<number>) => world.sync(TxPriorityQueue.fromIterable(Order.Number, elements))

/** The queue holds the elements in order, however they get into it. */
export const inserts = (a: Digit, b: Digit, c: Digit, d: Digit, split: 0 | 1 | 2 | 3 | 4) => {
  const elements = [a, b, c, d]
  const queue = make(elements.slice(0, split))
  world.sync(TxPriorityQueue.offerAll(queue, elements.slice(split)))
  same("offerAll", TxPriorityQueue.toArray(queue), sort(elements))

  const one = make(elements.slice(0, split))
  for (const element of elements.slice(split)) world.sync(TxPriorityQueue.offer(one, element))
  same("offer", TxPriorityQueue.toArray(one), sort(elements))

  const reverse = world.sync(TxPriorityQueue.make(Order.flip(Order.Number))(...elements))
  same("make in the reverse order", TxPriorityQueue.toArray(reverse), sort(elements).reverse())
}

/** Long queues: the insertion searches in growing steps, then by halves. */
export const insertsAnywhere = (length: 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9, first: Digit, second: Digit) => {
  const elements = Array.from({ length }, (_, index) => 2 * index)
  const more = [2 * first + 1, 2 * first + 2 * second + 3]
  const queue = make(elements)
  world.sync(TxPriorityQueue.offerAll(queue, more))
  same("offerAll", TxPriorityQueue.toArray(queue), sort([...elements, ...more]))
}

export const takes = (a: Digit, b: Digit, c: Digit, n: -1 | 0 | 1 | 2 | 3 | 4) => {
  const elements = [a, b, c]
  const sorted = sort(elements)
  const isLow = (element: number) => element < 2

  const one = make(elements)
  same("size", TxPriorityQueue.size(one), 3)
  same("isEmpty", TxPriorityQueue.isEmpty(one), false)
  same("isNonEmpty", TxPriorityQueue.isNonEmpty(one), true)
  same("peek", TxPriorityQueue.peek(one), sorted[0])
  same("peekOption", TxPriorityQueue.peekOption(one), Option.some(sorted[0]))
  same("take", TxPriorityQueue.take(one), sorted[0])
  same("takeOption", TxPriorityQueue.takeOption(one), Option.some(sorted[1]))
  same("the rest", TxPriorityQueue.toArray(one), sorted.slice(2))

  const some = make(elements)
  const count = Math.max(0, n)
  same("takeUpTo", TxPriorityQueue.takeUpTo(some, n), sorted.slice(0, count))
  same("takeAll", TxPriorityQueue.takeAll(some), sorted.slice(count))
  same("isEmpty", TxPriorityQueue.isEmpty(some), true)
  same("takeOption of nothing", TxPriorityQueue.takeOption(some), Option.none())
  same("peekOption of nothing", TxPriorityQueue.peekOption(some), Option.none())
  same("takeAll of nothing", TxPriorityQueue.takeAll(some), [])

  const removing = make(elements)
  world.sync(TxPriorityQueue.removeIf(removing, isLow))
  same("removeIf", TxPriorityQueue.toArray(removing), sorted.filter((element) => !isLow(element)))
  const retaining = make(elements)
  world.sync(TxPriorityQueue.retainIf(retaining, isLow))
  same("retainIf", TxPriorityQueue.toArray(retaining), sorted.filter(isLow))
}

/** Each law makes its own values, and the ids of fibers that it uses up don't matter to the others. @view */
export const oneState = () => 0
