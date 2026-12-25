// tla schema-fair-heap.tla.ts prints "Temporal property reachesTwo was violated" with a counterexample that
// stutters after the first step, although `increment` is fair and changes the state. It should print "No
// error has been found". With `let unused = 0` at the top level, which `other` sets to 1, it does.
class Counter {
  count = 0
}

const counter = new Counter()

/** @fair */
export const increment = () => {
  if (counter.count < 2) counter.count++
}

/** @eventually */
export const reachesTwo = () => counter.count === 2
