// @mutant Order.ts :: O(that, self) => O(self, that)
// @mutant Order.ts :: return that(a1, a2) => return that(a2, a1)
// @mutant Order.ts :: self(f(b1), f(b2)) => self(f(b2), f(b1))
// @mutant Equivalence.ts :: self(x, y) && that(x, y) => self(x, y) || that(x, y)
import * as Equivalence from "effect/Equivalence"
import * as Order from "effect/Order"

type Element = 1 | 2 | 3
type Table = ReadonlyArray<ReadonlyArray<number | boolean>>
type Call =
  | { readonly op: "none" }
  | { readonly op: "flip" | "fromOrder"; readonly self: Table }
  | { readonly op: "combine" | "both"; readonly self: Table; readonly that: Table }
  | { readonly op: "mapInput" | "mapEquivalence"; readonly self: Table; readonly f: ReadonlyArray<number> }

const elements: ReadonlyArray<Element> = [1, 2, 3]
const tabulate = (f: (self: Element, that: Element) => number | boolean): Table =>
  elements.map((x) => elements.map((y) => f(x, y)))
const look = (table: Table): any => (x: Element, y: Element) => table[x - 1][y - 1]
const triples = [0, 1, 2].flatMap((a) => [0, 1, 2].flatMap((b) => [0, 1, 2].map((c) => [a, b, c])))
const functions = triples.map((triple) => triple.map((n) => n + 1))
const distinct = (tables: ReadonlyArray<Table>) => [...new Map(tables.map((table) => [String(table), table])).values()]
/** The ranks reach every order and every equivalence of three elements. */
const orders = distinct(triples.map((ranks) => tabulate((x, y) => Math.sign(ranks[x - 1] - ranks[y - 1]))))
const equivalences = distinct(triples.map((ranks) => tabulate((x, y) => ranks[x - 1] === ranks[y - 1])))

const calls: ReadonlyArray<Call> = [
  ...orders.flatMap((self): Array<Call> => [
    { op: "flip", self },
    { op: "fromOrder", self },
    ...orders.map((that) => ({ op: "combine" as const, self, that })),
    ...functions.map((f) => ({ op: "mapInput" as const, self, f }))
  ]),
  ...equivalences.flatMap((self): Array<Call> => [
    ...equivalences.map((that) => ({ op: "both" as const, self, that })),
    ...functions.map((f) => ({ op: "mapEquivalence" as const, self, f }))
  ])
]

const run = (call: Call): Table => {
  switch (call.op) {
    case "none":
      return tabulate(Order.alwaysEqual<Element>())
    case "flip":
      return tabulate(Order.flip(look(call.self)))
    case "combine":
      return tabulate(Order.combine(look(call.self), look(call.that)))
    case "mapInput":
      return tabulate(Order.mapInput(look(call.self), (x: Element) => call.f[x - 1]))
    case "both":
      return tabulate(Equivalence.combine(look(call.self), look(call.that)))
    case "mapEquivalence":
      return tabulate(Equivalence.mapInput(look(call.self), (x: Element) => call.f[x - 1]))
    case "fromOrder":
      return tabulate(Equivalence.make((x: Element, y: Element) => look(call.self)(x, y) === 0))
  }
}

let count = 0

export const next = () => {
  if (count < calls.length) count++
}

/** @refines ./Orders.tla */
export const refinesOrders = () => {
  const call: Call = count === 0 ? { op: "none" } : calls[count - 1]
  return { call, answer: run(call) }
}
