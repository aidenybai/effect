// @mutant reactivity/AtomRef.ts :: const next = a[this._prop] => const next = previous
// @mutant reactivity/AtomRef.ts :: this.value.splice(index, 0, ref) => this.value.splice(index, 1, ref)
// @mutant reactivity/AtomRef.ts :: const next = this.transform(a) => const next = previous
import * as AtomRef from "effect/reactivity/AtomRef"
import { check } from "../../src/World.ts"

type Bit = 0 | 1

interface Point {
  readonly x: number
  readonly y: number
}

const point = AtomRef.make<Point>({ x: 0, y: 0 })
const x = point.prop("x")
const y = point.prop("y")
const sum = point.map(({ x, y }) => x + y)
const isEven = sum.map((sum) => sum % 2 === 0)
const refs: ReadonlyArray<AtomRef.ReadonlyRef<unknown>> = [point, x, y, sum, isEven]

const items = AtomRef.collection<number>([0])
/** What the collection has to hold, with the refs that were taken out. */
let expected: Array<AtomRef.AtomRef<number>> = [...items.value]
let removed: AtomRef.AtomRef<number> | undefined

let heard: Array<readonly [index: number, value: unknown]> = []
let sizes: Array<number> = []

refs.forEach((ref, index) =>
  ref.subscribe((value) => {
    heard.push([index, value])
  })
)
items.subscribe((refs) => {
  sizes.push(refs.length)
})

/** Every listener hears the new value once if it changed, and nothing otherwise. */
const act = (change: () => void) => {
  const before = refs.map((ref) => ref.value)
  change()
  refs.forEach((ref, index) => {
    const values = heard.filter((entry) => entry[0] === index).map((entry) => entry[1])
    const isChanged = index === 0
      ? (before[0] as Point).x !== point.value.x || (before[0] as Point).y !== point.value.y
      : before[index] !== ref.value
    check(values.length === (isChanged ? 1 : 0), "a listener was called for no change, or not for one")
    check(!isChanged || values[0] === ref.value, "a listener heard another value")
  })
  heard = []
}

export const setPoint = (nextX: Bit, nextY: Bit) => {
  if (expected.length !== 1) return false
  act(() => {
    point.set({ x: nextX, y: nextY })
  })
  check(point.value.x === nextX && point.value.y === nextY, "the point has another value")
}

export const setProp = (name: "x" | "y", value: Bit) => {
  if (expected.length !== 1) return false
  const other = name === "x" ? point.value.y : point.value.x
  act(() => {
    if (name === "x") x.set(value)
    else y.update(() => value)
  })
  check((name === "x" ? x : y).value === value, "the property has another value")
  check((name === "x" ? point.value.y : point.value.x) === other, "the other property changed")
}

const change = (run: () => void, isChange: boolean) => {
  run()
  check(sizes.length === (isChange ? 1 : 0), "the collection told its listener about no change, or not about one")
  check(!isChange || sizes[0] === expected.length, "the listener saw the collection before the change")
  sizes = []
}

export const insert = (index: 0 | 1 | 2, value: Bit) => {
  if (expected.length === 3 || index > expected.length) return false
  const before = expected
  // The listener sees the new length while the call runs.
  expected = [...before, items.value[0]]
  change(() => {
    if (index === before.length) items.push(value)
    else items.insertAt(index, value)
  }, true)
  const ref = items.value[index]
  expected = [...before.slice(0, index), ref, ...before.slice(index)]
  check(!before.includes(ref) && ref.value === value, "the new item isn't there")
}

export const remove = (index: 0 | 1 | 2) => {
  if (index >= expected.length || expected.length === 1) return false
  const ref = expected[index]
  expected = expected.filter((other) => other !== ref)
  change(() => {
    items.remove(ref)
  }, true)
  removed = ref
}

export const removeAgain = () => {
  if (removed === undefined) return false
  const ref = removed
  change(() => {
    items.remove(ref)
  }, false)
  removed = undefined
}

export const setItem = (index: 0 | 1 | 2, value: Bit) => {
  if (index >= expected.length) return false
  const isChange = expected[index].value !== value
  change(() => {
    expected[index].set(value)
  }, isChange)
  check(expected[index].value === value, "the item has another value")
}

export const holdsItsItems = () =>
  items.value.length === expected.length && items.value.every((ref, index) => ref === expected[index]) &&
  items.toArray().every((value, index) => value === expected[index].value)

/** Keys count up, and are left out so that the search ends. @view */
export const view = () => [point.value.x, point.value.y, expected.map((ref) => ref.value), removed?.value]
