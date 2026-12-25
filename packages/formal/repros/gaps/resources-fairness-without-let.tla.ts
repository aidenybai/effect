// tla resources-fairness-without-let.tla.ts prints "Temporal property finishes was violated" with a trace
// that ends in stuttering. It should print "No error has been found": `increment` is fair and can still run.
// It does with an unused `let other = 0`: without a `let`, a step that only changes the heap isn't fair.
class Counter {
  count = 0
}

const counter = new Counter()

/** @fair */
export const increment = () => {
  if (counter.count < 2) counter.count++
}

/** @eventually */
export const finishes = () => counter.count === 2
