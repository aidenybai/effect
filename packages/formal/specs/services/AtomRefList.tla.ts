// @mutant reactivity/AtomRef.ts :: listener.next.prev = listener.prev => listener.next.prev = null
// @mutant reactivity/AtomRef.ts :: this.listeners.prev = listener => listener.prev = null
// @mutant reactivity/AtomRef.ts :: this.listeners = listener.next => this.listeners = null
import * as AtomRef from "effect/reactivity/AtomRef"

type Value = 0 | 1

const limit = 4

const ref = AtomRef.make<Value>(0)

/** The listeners in the order they subscribed. */
const listeners: Array<unknown> = []
const cancels: Array<() => void> = []
const isActive: Array<boolean> = []
const known: Array<Value> = []

const getHead = () => (ref as any).listeners
const getId = (listener: unknown) => listeners.indexOf(listener) + 1

export const subscribe = () => {
  if (listeners.length === limit) return false
  const index = listeners.length
  const cancel = ref.subscribe((value) => {
    known[index] = value
  })
  listeners.push(getHead())
  cancels.push(cancel)
  isActive.push(true)
  known.push(ref.value)
}

/** Only once for each, see repros/undecided/services-atom-ref-unsubscribe.ts. */
export const unsubscribe = (index: 0 | 1 | 2 | 3) => {
  if (index >= listeners.length || !isActive[index]) return false
  cancels[index]()
  isActive[index] = false
}

export const set = (value: Value) => {
  ref.set(value)
}

export const everyListenerKnowsTheValue = () => known.every((value, index) => !isActive[index] || value === ref.value)

/** @refines ./AtomRefList.tla */
export const spec = () => ({
  count: listeners.length,
  head: getId(getHead()),
  next: listeners.map((listener: any) => getId(listener.next)),
  prev: listeners.map((listener: any) => getId(listener.prev)),
  active: new Set(isActive.flatMap((active, index) => active ? [index + 1] : [])),
  value: ref.value,
  known: [...known]
})
