// `tla concurrency-throwing-action.tla.ts` prints only "No error has been found". It should at least print
// `"checkOnce throws (not a violation): one"`, as it does when the program has no state. The runner of this package
// needs that line to fail a law, so a law that throws through `check` passes unseen in a program with state.
// A law that runs an Effect has state too, because every fiber takes a new id.
let hasRun = false

export const checkOnce = (value: 0 | 1) => {
  if (hasRun) return
  hasRun = true
  if (value === 1) throw new Error("one")
}
