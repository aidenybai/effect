// @mutant Function.ts :: if (result !== a) { => if (result === a) {
// @mutant Function.ts :: const cache = new WeakMap<object, O>() => const cache = { get: (_: object): O | undefined => undefined, set: (_: object, _o: O) => {} }
import * as Function from "effect/Function"

type Name = "a" | "b" | "c"
const names: ReadonlyArray<Name> = ["a", "b", "c"]
const objects = { a: { name: "a" }, b: { name: "b" }, c: { name: "c" } } as const
type Item = (typeof objects)[Name]

let table: Record<Name, Name> = { a: "a", b: "a", c: "a" }
let idempotent = false
let runs: Record<Name, number> = { a: 0, b: 0, c: 0 }
/** What the docs say: known objects are the arguments, and the results of memoizeIdempotent. */
let known: ReadonlyArray<Name> = []
let expectedRuns: Record<Name, number> = { a: 0, b: 0, c: 0 }
let argument: Name | "none" = "none"
let result: Name | "none" = "none"
let wrapped: ((item: Item) => Item) | undefined = undefined

const compute = (item: Item): Item => {
  runs = { ...runs, [item.name]: runs[item.name] + 1 }
  return objects[table[item.name]]
}

/** Picks the function, and which of the two wrappers it gets. */
export const wrap = (a: Name, b: Name, c: Name, asIdempotent: boolean) => {
  if (wrapped !== undefined) return
  const next = { a, b, c }
  if (asIdempotent && names.some((name) => next[next[name]] !== next[name])) return
  table = next
  idempotent = asIdempotent
  wrapped = idempotent ? Function.memoizeIdempotent(compute) : Function.memoize(compute)
}

export const call = (name: Name) => {
  if (wrapped === undefined) return
  result = wrapped(objects[name]).name
  argument = name
  if (known.includes(name)) return
  expectedRuns = { ...expectedRuns, [name]: 1 }
  const added = idempotent ? [name, result] : [name]
  known = names.filter((name) => known.includes(name) || added.includes(name))
}

export const givesTheResult = () => argument === "none" || result === table[argument]
/** The function runs once for an unknown object, and never for a known one. */
export const runsForUnknownObjectsOnly = () => names.every((name) => runs[name] === expectedRuns[name])
