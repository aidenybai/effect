// `Atom.setIdleTTL` keeps an unused atom for at least the given time. It doesn't in two cases, where the timer
// gets a number that `setTimeout` can't take and fires after a millisecond:
// - `defaultIdleTTL: 0` makes the timer resolution 0, and rounding to a multiple of 0 gives NaN. A registry that
//   turns the default off loses the state of every atom with a TTL of its own.
// - a TTL of more than 2^31 milliseconds, about 25 days, is too long for one timer.
import * as Atom from "effect/reactivity/Atom"
import * as AtomRegistry from "effect/reactivity/AtomRegistry"

process.removeAllListeners("warning")

const isKept = async (ttl: "1 minute" | "20 days" | "30 days", options: { readonly defaultIdleTTL?: number }) => {
  const registry = AtomRegistry.make(options)
  const draft = Atom.setIdleTTL(Atom.make(""), ttl)
  const unmount = registry.mount(draft)
  registry.set(draft, "typed")
  unmount()
  await new Promise((resolve) => setTimeout(resolve, 100))
  const isKept = registry.get(draft) === "typed"
  console.log(ttl, options, isKept ? "kept" : "lost after 100 ms")
  return isKept
}

const results = [
  await isKept("1 minute", {}),
  await isKept("1 minute", { defaultIdleTTL: 0 }),
  await isKept("20 days", {}),
  await isKept("30 days", {})
]
process.exit(results.every((result) => result) ? 0 : 1)
