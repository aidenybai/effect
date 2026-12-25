// Any order of five calls on a list that gets at most five elements.
// @mutant MutableList.ts :: self.head = chunk.offset === chunk.array.length && chunk.next ? chunk.next : chunk => self.head = chunk
// @mutant MutableList.ts :: self.length += self.head.array.length => self.length += 1
// @mutant MutableList.ts :: } else if (!self.tail.mutable) { => } else if (false) {
// @mutant MutableList.ts :: chunk.offset += n - count => chunk.offset += n
import * as MutableList from "effect/MutableList"

const list = MutableList.make<number>()
/** Elements are numbered by their place. */
let top = 1
let bottom = 0
let out: ReadonlyArray<number> = []
let calls = 0
let isWrong = false
/** The last array that a caller passed without giving it away. */
let given: ReadonlyArray<number> = []
let givenSize = 0

const upTo = (first: number, size: number): Array<number> => Array.from({ length: size }, (_, index) => first + index)

const call = (run: () => ReadonlyArray<number>, size = 0) => {
  if (calls === 5 || top - bottom - 1 + size > 5) return
  calls++
  out = run()
}

/** The list, read from the buckets. */
const items = () => {
  const items: Array<number> = []
  for (let bucket = list.head; bucket !== undefined; bucket = bucket.next) {
    items.push(...bucket.array.slice(bucket.offset))
  }
  return items
}

const firsts = () => {
  const firsts: Array<number> = []
  for (let bucket = list.head; bucket !== undefined; bucket = bucket.next) {
    firsts.push(bucket.array[bucket.offset])
  }
  return firsts
}

const isSorted = (values: ReadonlyArray<number>) =>
  values.every((value, index) => index === 0 || values[index - 1] < value)

export const append = () =>
  call(() => {
    MutableList.append(list, top++)
    return []
  }, 1)

export const appendAll = (isMutable: boolean) =>
  call(() => {
    const batch = upTo(top, 2)
    if (!isMutable) {
      given = batch
      givenSize = 2
    }
    top += 2
    const size = MutableList.appendAllUnsafe(list, batch, isMutable)
    if (size !== 2) isWrong = true
    return []
  }, 2)

export const prepend = () =>
  call(() => {
    MutableList.prepend(list, bottom--)
    return []
  }, 1)

export const prependAll = (isMutable: boolean) =>
  call(() => {
    bottom -= 2
    if (isMutable) MutableList.prependAllUnsafe(list, upTo(bottom + 1, 2), true)
    else MutableList.prependAll(list, upTo(bottom + 1, 2))
    return []
  }, 2)

export const addNothing = () =>
  call(() => {
    MutableList.prependAll(list, [])
    if (MutableList.appendAll(list, []) !== 0) isWrong = true
    return []
  })

export const take = () =>
  call(() => {
    const taken = MutableList.take(list)
    return taken === MutableList.Empty ? [] : [taken]
  })

export const takeN = (size: 1 | 2 | 3) => call(() => MutableList.takeN(list, size))

export const takeNVoid = (size: 1 | 2 | 3) =>
  call(() => {
    MutableList.takeNVoid(list, size)
    return []
  })

export const keepEven = () =>
  call(() => {
    MutableList.filter(list, (item) => item % 2 === 0)
    return []
  })

export const clear = () =>
  call(() => {
    MutableList.clear(list)
    return []
  })

export const readsTheList = () => {
  const expected = items()
  return !isWrong && isSorted(expected) && isSorted(out) &&
    MutableList.toArray(list).join() === expected.join() &&
    MutableList.toArrayN(list, 2).join() === expected.slice(0, 2).join()
}

export const leavesTheCallersArray = () => given.length === givenSize

/** @refines ./MutableList.tla */
export const refinesMutableList = () => ({
  items: new Set(items()),
  firsts: new Set(firsts()),
  length: list.length,
  out: new Set(out),
  top,
  bottom
})
