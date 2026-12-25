// @mutant Duration.ts :: if (s === "NegativeInfinity" && t === "Infinity") return zero => if (s === "NegativeInfinity" && t === "Infinity") return infinity
// @mutant Duration.ts :: millis: sign * Number(ms % bigint1e3) => millis: sign * Number(ms)
// @mutant Duration.ts :: Number(sign * (absolute % bigint1e9)) => Number(absolute % bigint1e9)
import * as Duration from "effect/Duration"

interface Operand {
  readonly tag: "Millis" | "Nanos" | "Infinity" | "NegativeInfinity"
  readonly amount: number
}
type Call =
  | { readonly op: "none" }
  | { readonly op: "sum" | "subtract" | "order" | "equals"; readonly self: Operand; readonly that: Operand }
  | { readonly op: "negate" | "abs" | "parts" | "hrtime"; readonly self: Operand }
  | { readonly op: "times" | "eighths"; readonly self: Operand; readonly factor: number }

const finite: ReadonlyArray<Operand> = [
  ...[0, 1, -1, 3, -20].map((amount): Operand => ({ tag: "Millis", amount })),
  ...[1, -1, 3, -4, 5, 999999, 1000000, -1000001, 20000000, -20000000].map((amount): Operand => ({
    tag: "Nanos",
    amount
  }))
]
const long: ReadonlyArray<Operand> = [{ tag: "Millis", amount: 2001 }, { tag: "Nanos", amount: -2000000001 }]
const operands: ReadonlyArray<Operand> = [
  ...finite,
  { tag: "Infinity", amount: 0 },
  { tag: "NegativeInfinity", amount: 0 }
]

const calls: ReadonlyArray<Call> = [
  { op: "none" },
  ...(["sum", "subtract", "order", "equals"] as const).flatMap((op) =>
    operands.flatMap((self) => operands.map((that): Call => ({ op, self, that })))
  ),
  ...(["negate", "abs"] as const).flatMap((op) => operands.map((self): Call => ({ op, self }))),
  ...operands.flatMap((self) => [0, 1, -1, 2, -7].map((factor): Call => ({ op: "times", self, factor }))),
  ...finite.flatMap((self) => [1, -1, 3, 4, -4, 5, 11].map((factor): Call => ({ op: "eighths", self, factor }))),
  ...(["parts", "hrtime"] as const).flatMap((op) => [...finite, ...long].map((self): Call => ({ op, self })))
]

const make = ({ amount, tag }: Operand) => {
  switch (tag) {
    case "Millis":
      return Duration.millis(amount)
    case "Nanos":
      return Duration.nanos(BigInt(amount))
    case "Infinity":
      return Duration.infinity
    case "NegativeInfinity":
      return Duration.negativeInfinity
  }
}

const answerOf = ({ value }: Duration.Duration): { readonly duration: Operand } => ({
  duration: {
    tag: value._tag,
    amount: value._tag === "Millis" ? value.millis : value._tag === "Nanos" ? Number(value.nanos) : 0
  }
})

/** A part that is 0 has the sign of its duration, and TLA+ has one 0. */
const unsigned = (n: number) => n + 0

const run = (call: Call) => {
  switch (call.op) {
    case "none":
      return { none: true }
    case "sum":
      return answerOf(Duration.sum(make(call.self), make(call.that)))
    case "subtract":
      return answerOf(Duration.subtract(make(call.self), make(call.that)))
    case "order":
      return { order: Duration.Order(make(call.self), make(call.that)) }
    case "equals":
      return { equal: Duration.equals(make(call.self), make(call.that)) }
    case "negate":
      return answerOf(Duration.negate(make(call.self)))
    case "abs":
      return answerOf(Duration.abs(make(call.self)))
    case "times":
      return answerOf(Duration.times(make(call.self), call.factor))
    case "eighths":
      return { nanos: Number(Duration.toNanosUnsafe(Duration.times(make(call.self), call.factor / 8))) }
    case "parts": {
      const { days, hours, millis, minutes, nanos, seconds } = Duration.parts(Duration.abs(make(call.self)))
      return { parts: { days, hours, minutes, seconds, millis, nanos } }
    }
    case "hrtime": {
      const [seconds, nanos] = Duration.toHrTime(make(call.self))
      return { hrtime: { seconds: unsigned(seconds), nanos: unsigned(nanos) } }
    }
  }
}

let count = 0

/** Makes the next call. */
export const next = () => {
  if (count < calls.length - 1) count++
}

/** @refines ./Durations.tla */
export const refinesDurations = () => ({ call: calls[count], answer: run(calls[count]) })
