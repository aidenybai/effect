// @mutant internal/matcher.ts :: if (Result.isSuccess(this.value)) { => if (Result.isFailure(this.value)) {
// @mutant internal/matcher.ts :: _case._tag === "Not" && _case.guard(this.provided) === false => _case._tag === "Not" && _case.guard(this.provided) === true
// @mutant internal/matcher.ts :: _case.guard(input) === (_case._tag === "When") => _case.guard(input) === (_case._tag === "Not")
// @mutant internal/matcher.ts :: [...this.cases, _case] => [_case, ...this.cases]
import * as Match from "effect/Match"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

type Input = 1 | 2 | 3
const inputs: ReadonlyArray<Input> = [1, 2, 3]

interface Case {
  readonly isWhen: boolean
  readonly guard: ReadonlyArray<Input>
}

let cases: ReadonlyArray<Case> = []
let asked: Input = 1

export const add = (isWhen: boolean, has1: boolean, has2: boolean, has3: boolean) => {
  if (cases.length === 2) return
  cases = [...cases, { isWhen, guard: inputs.filter((i) => [has1, has2, has3][i - 1]) }]
}

export const ask = (input: Input) => {
  asked = input
}

/** Both matchers as functions of an input, with 0 for none. */
const typeMatcher = (input: Input): number => {
  let matcher: Match.Matcher<number, any, any, number, never> = Match.type<number>() as never
  cases.forEach(({ guard, isWhen }, i) => {
    const accepts = (n: number) => guard.some((m) => m === n)
    const handler = (n: number) => {
      check(n === input, "a handler gets the input")
      return i + 1
    }
    matcher = isWhen ? Match.when(accepts, handler)(matcher) as never : Match.not(accepts, handler)(matcher) as never
  })
  const result = Match.result(matcher)(input)
  const taken = Match.orElse(() => 0)(matcher)(input)
  check(Option.getOrElse(Match.option(matcher)(input), () => 0) === taken, "option")
  check(Result.isResult(result) && Result.getOrElse(result, () => 0) === taken, "result")
  check(!Result.isFailure(result) || result.failure === input, "result fails with the input")
  let exhausted = 0
  try {
    exhausted = Match.exhaustive(matcher as never as Match.Matcher<number, any, never, number, never>)(input)
  } catch {
    check(taken === 0, "exhaustive throws only without a case")
  }
  check(exhausted === taken, "exhaustive")
  return taken
}

const valueMatcher = (input: Input): number => {
  let calls = 0
  let matcher: any = Match.value<number>(input)
  cases.forEach(({ guard, isWhen }, i) => {
    const accepts = (n: number) => guard.some((m) => m === n)
    const handler = () => {
      calls++
      return i + 1
    }
    matcher = isWhen ? Match.when(accepts, handler)(matcher) : Match.not(accepts, handler)(matcher)
  })
  const taken: number = Match.orElse(() => 0)(matcher) as never
  check(calls === (taken === 0 ? 0 : 1), "one handler is called, once")
  return taken
}

/** @refines ./Matchers.tla */
export const refinesMatchers = () => ({
  cases: cases.map(({ guard, isWhen }) => ({ isWhen, guard: new Set(guard) })),
  decided: inputs.map(valueMatcher),
  asked,
  answer: typeMatcher(asked)
})
