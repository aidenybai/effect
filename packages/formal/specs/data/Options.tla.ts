// @mutant Option.ts :: isNone(self) ? that() : self => isNone(self) ? self : that()
// @mutant Option.ts :: if (isNone(that)) return self => if (isNone(that)) return none()
// @mutant internal/result.ts :: isSuccess(self) ? option.none : option.some(self.failure) => isSuccess(self) ? option.none : option.none
// @mutant Result.ts :: isFailure(self) ? succeed(self.failure) : fail(self.success) => isFailure(self) ? self as any : fail(self.success)
// @mutant Filter.ts :: if (Result.isFailure(rightOut)) return Result.fail(input) => if (Result.isFailure(rightOut)) return rightOut as any
import * as Combiner from "effect/Combiner"
import * as Filter from "effect/Filter"
import * as Option from "effect/Option"
import * as Reducer from "effect/Reducer"
import * as Result from "effect/Result"

const values = [1, 2]
const options = [Option.none<number>(), ...values.map(Option.some)]
const results = [...values.map((a) => Result.succeed(a)), ...values.map((e) => Result.fail(e))] as ReadonlyArray<
  Result.Result<number, number>
>
/** The functions from the values, as the pairs of their results. */
const functions = <A>(targets: ReadonlyArray<A>) => targets.flatMap((a) => targets.map((b) => [a, b]))

const larger = Combiner.make<number>(Math.max)

interface Call {
  readonly op: string
  readonly [key: string]: unknown
}
const calls: ReadonlyArray<Call> = [
  { op: "none" },
  ...options.flatMap((self): Array<Call> => [
    ...functions(values).map((f) => ({ op: "map", self, f })),
    ...functions(options).map((f) => ({ op: "flatMap", self, k: f })),
    ...functions([true, false]).map((f) => ({ op: "filter", self, p: f })),
    ...["orElse", "zipWith", "merge", "mergeFailFast"].flatMap((op) => options.map((that) => ({ op, self, that }))),
    ...values.map((error) => ({ op: "fromOption", self, error }))
  ]),
  ...results.flatMap((self): Array<Call> => [
    ...["getSuccess", "getFailure", "flip"].map((op) => ({ op, self })),
    ...["mapResult", "mapError"].flatMap((op) => functions(values).map((f) => ({ op, self, f }))),
    ...functions(functions(values)).map(([f, g]) => ({ op: "mapBoth", self, f, g })),
    ...["flatMapResult", "orElseResult"].flatMap((op) => functions(results).map((k) => ({ op, self, k })))
  ]),
  ...["or", "compose", "composePassthrough"].flatMap((op) =>
    functions(results).flatMap((p) =>
      [[1, 4], [3, 2]].map(([a, b]) => ({ op, input: 1, p, q: [results[a - 1], results[b - 1]] }))
    )
  )
]

const run = ({ op, self, that, f, g, k, p, q, input, error }: any): unknown => {
  const at = (table: ReadonlyArray<any>) => (a: number) => table[a - 1]
  switch (op) {
    case "none":
      return Option.none()
    case "map":
      return Option.map(self, at(f))
    case "flatMap":
      return Option.flatMap(self, at(k))
    case "filter":
      return Option.filter(self, at(p))
    case "orElse":
      return Option.orElse(self, () => that)
    case "zipWith":
      return Option.zipWith(self, that, Math.max)
    case "merge":
      return Option.makeReducer(larger).combine(self, that)
    case "mergeFailFast":
      return Option.makeReducerFailFast(Reducer.make<number>(Math.max, 0)).combine(self, that)
    case "fromOption":
      return Result.fromOption(self, () => error)
    case "getSuccess":
      return Result.getSuccess(self)
    case "getFailure":
      return Result.getFailure(self)
    case "flip":
      return Result.flip(self)
    case "mapResult":
      return Result.map(self, at(f))
    case "mapError":
      return Result.mapError(self, at(f))
    case "mapBoth":
      return Result.mapBoth(self, { onSuccess: at(f), onFailure: at(g) })
    case "flatMapResult":
      return Result.flatMap(self, at(k))
    case "orElseResult":
      return Result.orElse(self, at(k))
    case "or":
      return Filter.or(at(p), at(q))(input)
    case "compose":
      return Filter.compose(at(p), at(q))(input)
    case "composePassthrough":
      return Filter.composePassthrough(at(p), at(q))(input)
  }
}

/** Shows options and results as the records of the spec. */
const show = (value: any): any =>
  Array.isArray(value)
    ? value.map(show)
    : Option.isOption(value)
    ? Option.isNone(value) ? { tag: "None" } : { tag: "Some", value: value.value }
    : Result.isResult(value)
    ? Result.isFailure(value) ? { tag: "Failure", failure: value.failure } : { tag: "Success", success: value.success }
    : value

let count = 0

export const next = () => {
  if (count < calls.length - 1) count++
}

/** @refines ./Options.tla */
export const refinesOptions = () => ({
  call: Object.fromEntries(Object.entries(calls[count]).map(([key, value]) => [key, show(value)])),
  answer: show(run(calls[count]))
})
