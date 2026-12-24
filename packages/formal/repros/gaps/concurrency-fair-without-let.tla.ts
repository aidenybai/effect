// `tla concurrency-fair-without-let.tla.ts` prints "Temporal property reachesThree was violated", with a
// trace that stutters where `step` can still count. It should pass, since `step` is fair. It does pass
// once the program has a top-level `let`, even one that never changes.
class Counter {
  value = 0
  add() {
    this.value++
  }
}

const counter = new Counter()

/** @fair */
export const step = () => {
  if (counter.value < 3) counter.add()
}

/** @eventually */
export const reachesThree = () => counter.value === 3
