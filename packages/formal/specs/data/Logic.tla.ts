// @mutant Boolean.ts :: self ? that : true => self ? true : that
// @mutant Boolean.ts :: if (b) { => if (!b) {
// @mutant Predicate.ts :: antecedent(a) ? consequent(a) : true => antecedent(a) ? consequent(a) : false
// @mutant Predicate.ts :: self(a) === that(a) => self(a) !== that(a)
import * as Bool from "effect/Boolean"
import * as Predicate from "effect/Predicate"

type Binary = "and" | "or" | "nand" | "nor" | "xor" | "eqv" | "implies"
type Call =
  | { readonly op: "none" }
  | { readonly op: Binary; readonly self: boolean; readonly that: boolean }
  | { readonly op: "not"; readonly self: boolean }
  | { readonly op: "every" | "some"; readonly list: ReadonlyArray<boolean> }

const booleans = [false, true]
const operators: ReadonlyArray<Binary> = ["and", "or", "nand", "nor", "xor", "eqv", "implies"]
const lists: Array<ReadonlyArray<boolean>> = [[]]
for (let i = 0; lists[i].length < 5; i++) {
  for (const last of booleans) lists.push([...lists[i], last])
}

const calls: ReadonlyArray<Call> = [
  { op: "none" },
  ...operators.flatMap((op) => booleans.flatMap((self) => booleans.map((that): Call => ({ op, self, that })))),
  ...booleans.map((self): Call => ({ op: "not", self })),
  ...(["every", "some"] as const).flatMap((op) => lists.map((list): Call => ({ op, list })))
]

const forBooleans = { ...Bool }
const forPredicates = { ...Predicate }

/** `input` is the only value for which the predicate is `b`. */
const input = 5
const lift = (b: boolean): Predicate.Predicate<number> => (n) => n === input ? b : !b

const reading = <A>(list: ReadonlyArray<A>, use: (items: Iterable<A>) => boolean) => {
  let read = 0
  const value = use({
    *[Symbol.iterator]() {
      for (const item of list) {
        read++
        yield item
      }
    }
  })
  return { value, read }
}

const agree = <A>(boolean: A, predicate: A) =>
  JSON.stringify(boolean) === JSON.stringify(predicate) ? boolean : { boolean, predicate }

const run = (call: Call) => {
  switch (call.op) {
    case "none":
      return { none: true }
    case "not":
      return agree({ value: Bool.not(call.self) }, { value: Predicate.not(lift(call.self))(input) })
    case "every":
    case "some":
      return agree(
        reading(call.list, forBooleans[call.op]),
        reading(call.list.map(lift), (predicates) => forPredicates[call.op](predicates)(input))
      )
    default:
      return agree(
        { value: forBooleans[call.op](call.self, call.that) },
        { value: forPredicates[call.op](lift(call.self), lift(call.that))(input) }
      )
  }
}

let count = 0

/** Makes the next call. */
export const next = () => {
  if (count < calls.length - 1) count++
}

/** @refines ./Logic.tla */
export const refinesLogic = () => ({ call: calls[count], answer: run(calls[count]) })
