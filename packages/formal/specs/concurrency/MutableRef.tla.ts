// Every operation of MutableRef answers and leaves what Refs.tla says.
// @mutant MutableRef.ts :: if (Equal.equals(oldValue, self.current)) { => if (true) {
import * as MutableRef from "effect/MutableRef"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"

type Value = 0 | 1 | 2

export const mutableRefAgrees = (a: Value, b: Value) => {
  const f = (value: number): number => {
    check(value === a, "gets the current value")
    return b
  }
  const expect = (
    name: string,
    run: (ref: MutableRef.MutableRef<number>) => unknown,
    answer: unknown,
    left: number
  ) => {
    const ref = MutableRef.make<number>(a)
    const actual = run(ref)
    check(actual === (answer === "ref" ? ref : answer), `${name} answers ${String(actual)}`)
    check(MutableRef.get(ref) === left, `${name} leaves ${MutableRef.get(ref)}`)
  }
  expect("set", (ref) => MutableRef.set(ref, b), "ref", b)
  expect("setLast", MutableRef.set<number>(b), "ref", b)
  expect("getAndSet", (ref) => MutableRef.getAndSet(ref, b), a, b)
  expect("setAndGet", (ref) => MutableRef.setAndGet(ref, b), b, b)
  expect("update", (ref) => MutableRef.update(ref, f), "ref", b)
  expect("getAndUpdate", (ref) => MutableRef.getAndUpdate(ref, f), a, b)
  expect("updateAndGet", (ref) => MutableRef.updateAndGet(ref, f), b, b)
  expect("increment", MutableRef.increment, "ref", a + 1)
  expect("decrement", MutableRef.decrement, "ref", a - 1)
  expect("getAndIncrement", MutableRef.getAndIncrement, a, a + 1)
  expect("getAndDecrement", MutableRef.getAndDecrement, a, a - 1)
  expect("incrementAndGet", MutableRef.incrementAndGet, a + 1, a + 1)
  expect("decrementAndGet", MutableRef.decrementAndGet, a - 1, a - 1)
}

export const togglesBack = (a: boolean) => {
  const ref = MutableRef.make(a)
  check(MutableRef.get(MutableRef.toggle(ref)) === !a, "toggles")
  check(MutableRef.get(MutableRef.toggle(ref)) === a, "toggles back")
}

export const comparesAndSets = (a: Value, old: Value, next: Value) => {
  const ref = MutableRef.make<number>(a)
  check(MutableRef.compareAndSet(ref, old, next) === (a === old), "says whether it was the old value")
  check(MutableRef.get(ref) === (a === old ? next : a), "sets it only then")
  // Values that are equal but not the same object also match.
  const option = MutableRef.make(Option.some<number>(a))
  check(MutableRef.compareAndSet(option, Option.some(old), Option.some(next)) === (a === old), "compares")
}
