// An atom with an idle TTL is disposed "after inactivity" of that long (`Atom.setIdleTTL`), so a draft that was in
// use 10 milliseconds ago should live for another 400. But when a derived atom reaches the end of its own TTL, that
// TTL is subtracted from the one of the atoms it read, as if nobody else had used them since. The draft is lost at
// once with everything the user typed. Without the derived atom it's kept.
import * as Atom from "effect/reactivity/Atom"
import * as AtomRegistry from "effect/reactivity/AtomRegistry"

const wait = (millis: number) => new Promise((resolve) => setTimeout(resolve, millis))

const isKept = async (isCounted: boolean) => {
  const registry = AtomRegistry.make({ defaultIdleTTL: 400 })
  const draft = Atom.make("")
  const count = Atom.make((get) => get(draft).length)

  const closeEditor = registry.mount(draft)
  registry.set(draft, "typed")
  if (isCounted) {
    const closeCounter = registry.mount(count)
    closeCounter()
  }
  await wait(380)
  closeEditor()
  const closed = Date.now()
  await wait(250)
  const isKept = registry.get(draft) === "typed"
  console.log(isCounted ? "with a counter:" : "alone:", isKept ? "kept" : "lost", `${Date.now() - closed} ms after`)
  return isKept
}

const results = [await isKept(false), await isKept(true)]
process.exit(results.every((result) => result) ? 0 : 1)
