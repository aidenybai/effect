// @heap 10000
// @mutant reactivity/AsyncResult.ts :: ? result.previousSuccess => ? Option.none()
// @mutant reactivity/AsyncResult.ts :: return isSuccess(next) ? Option.some(next) : Option.none() => return Option.some(next as any)
// @mutant reactivity/AsyncResult.ts :: Option.map(encoded.previousSuccess, (ps) => Option.map(Option.none<any>(), (ps)
// @mutant reactivity/AsyncResult.ts :: if (Option.isNone(entryValue)) { => if (false) {
import * as Cause from "effect/Cause"
import * as Exit from "effect/Exit"
import * as Option from "effect/Option"
import * as AsyncResult from "effect/reactivity/AsyncResult"
import * as Schema from "effect/Schema"
import { check } from "../../src/World.ts"

// The hash of a cause starts as a random number, and any number will do.
Math.random = () => 0.5
Date.now = () => 9

type Result<A = number> = AsyncResult.AsyncResult<A, string>
type Bit = 0 | 1
/** Picks one of `results`. */
type Index = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9

const causes = [Cause.fail("no"), Cause.die("broken")]
const success = (value: number, waiting: boolean, timestamp: number): AsyncResult.Success<number, string> =>
  AsyncResult.success(value, { waiting, timestamp })

const results: ReadonlyArray<Result> = [
  AsyncResult.initial(),
  AsyncResult.initial(true),
  success(0, false, 1),
  success(1, false, 2),
  success(1, true, 3),
  AsyncResult.failure(causes[0]),
  AsyncResult.failure(causes[1], { waiting: true }),
  AsyncResult.failure(causes[0], { previousSuccess: Option.some(success(0, false, 4)) }),
  AsyncResult.failure(causes[1], { previousSuccess: Option.some(success(1, true, 5)) }),
  AsyncResult.failure(causes[0], { previousSuccess: Option.some(success(1, false, 6)), waiting: true })
]

/** Everything there is to see of a result. */
const show = (result: Result<unknown>): string =>
  result._tag === "Initial"
    ? `initial ${result.waiting}`
    : result._tag === "Success"
    ? `success ${result.value} ${result.waiting} ${result.timestamp}`
    : `failure ${causes.indexOf(result.cause as any)} ${result.waiting} (${
      Option.isSome(result.previousSuccess) ? show(result.previousSuccess.value) : ""
    })`

const isSame = (self: Result<unknown>, that: Result<unknown>) => show(self) === show(that)

const last = (result: Result): Result | undefined =>
  result._tag === "Success"
    ? result
    : result._tag === "Failure"
    ? Option.getOrUndefined(result.previousSuccess)
    : undefined

/** Two functions whose result depends on the value, the flag and the time. */
const toResult = (offset: number) => (value: number, previous: AsyncResult.Success<number, string>): Result =>
  results[(value + offset + previous.timestamp) % results.length]

export const mapObeysTheLaws = (index: Index) => {
  const result = results[index]
  const f = (n: number) => n + 1
  const g = (n: number) => n * 3
  check(isSame(AsyncResult.map(result, (n) => n), result), "map changed something")
  check(
    isSame(AsyncResult.map(AsyncResult.map(result, f), g), AsyncResult.map(result, (n) => g(f(n)))),
    "two maps aren't one"
  )
  check(
    isSame(
      AsyncResult.map(result, f),
      AsyncResult.flatMap(result, (n, previous) => AsyncResult.success(f(n), previous))
    ),
    "map isn't flatMap"
  )
}

export const flatMapObeysTheLaws = (index: Index, first: Index, second: Index) => {
  const result = results[index]
  const f = toResult(first)
  const g = toResult(second)
  check(isSame(AsyncResult.flatMap(result, (_, previous) => previous), result), "flatMap changed something")
  if (AsyncResult.isSuccess(result)) {
    check(isSame(AsyncResult.flatMap(result, f), f(result.value, result)), "flatMap returned another result")
  }
  check(
    isSame(
      AsyncResult.flatMap(AsyncResult.flatMap(result, f), g),
      AsyncResult.flatMap(result, (n, previous) => AsyncResult.flatMap(f(n, previous), g))
    ),
    "flatMap isn't associative"
  )
}

export const failuresKeepTheLastSuccess = (index: Index, cause: Bit) => {
  const result = results[index]
  const failure = AsyncResult.failureWithPrevious(causes[cause], { previous: Option.some(result) })
  check(failure.cause === causes[cause] && last(failure) === last(result), "the last success is another one")
  check(AsyncResult.getOrElse(failure, () => -1) === AsyncResult.getOrElse(result, () => -1), "the value changed")
  check(AsyncResult.getOrElse(result, () => -1) === (last(result) as any ?? { value: -1 }).value, "another value")
  const fromExit = AsyncResult.fromExitWithPrevious(Exit.failCause(causes[cause]), Option.some(result))
  check(isSame(fromExit, failure), "an exit gives another failure")
}

export const waitingOnlyChangesTheFlag = (index: Index) => {
  const result = results[index]
  const waiting = AsyncResult.waiting(result)
  check(waiting.waiting && AsyncResult.waiting(waiting) === waiting, "it isn't waiting")
  check(waiting._tag === result._tag && last(waiting)?._tag === last(result)?._tag, "it has another tag")
  check(AsyncResult.getOrElse(waiting, () => -1) === AsyncResult.getOrElse(result, () => -1), "it has another value")
  const touched = AsyncResult.waiting(result, { touch: true })
  check(touched._tag !== "Success" || touched.timestamp === 9, "it wasn't touched")
}

export const exitsHaveTheOutcome = (index: Index) => {
  const result = results[index]
  const exit = AsyncResult.toExit(result)
  if (result._tag === "Success") check(Exit.isSuccess(exit) && exit.value === result.value, "another value")
  if (result._tag === "Failure") check(Exit.isFailure(exit) && exit.cause === result.cause, "another cause")
  if (result._tag === "Initial") check(Exit.isFailure(exit), "a result that isn't there")
}

/** `all` is the first result that isn't a success, or a success with all the values. */
export const allStopsAtTheFirst = (first: Index, second: Index) => {
  const pair = [results[first], results[second]] as const
  const result = AsyncResult.all(pair)
  const stop = pair.find((result) => result._tag !== "Success")
  if (stop === undefined) {
    check(result._tag === "Success" && result.waiting === (pair[0].waiting || pair[1].waiting), "it should succeed")
    check(result._tag === "Success" && result.value.every((n, i) => n === (pair[i] as any).value), "other values")
  } else if (stop._tag === "Initial") {
    check(result === stop as any, "it should be the first result")
  } else {
    check(result._tag === "Failure" && result.cause === stop.cause, "it should fail with the first cause")
    const lasts = pair.map(last)
    const previous = AsyncResult.getOrElse(result, () => undefined)
    check(
      lasts.includes(undefined)
        ? previous === undefined
        : previous !== undefined && lasts.every((last, index) => (last as any).value === previous[index]),
      "it should have the last value of both, or none"
    )
  }
}

/** Exactly one of the handlers runs, and it's the first that fits. */
export const builderPicksTheFirst = (index: Index, isWaitingFirst: boolean) => {
  const result = results[index]
  const start = AsyncResult.builder(result)
  const output =
    (isWaitingFirst ? start.onWaiting(() => "waiting") : start as any as ReturnType<typeof start.onWaiting>)
      .onInitial(() => "initial")
      .onError(() => "error")
      .onDefect(() => "defect")
      .onSuccess(() => "success")
      .orElse(() => "nothing")
  const expected = isWaitingFirst && result.waiting
    ? "waiting"
    : result._tag === "Initial"
    ? "initial"
    : result._tag === "Success"
    ? "success"
    : result.cause === causes[0]
    ? "error"
    : "defect"
  check(output === expected, "another handler ran")
}

const codec = Schema.toCodecJson(AsyncResult.Schema({ success: Schema.Number, error: Schema.String }))
const encode = Schema.encodeUnknownSync(codec)
const decode = Schema.decodeUnknownSync(codec)

export const jsonRoundTrip = (index: Index) => {
  const result = results[index]
  const decoded = decode(encode(result))
  check(
    decoded._tag === result._tag && decoded.waiting === result.waiting &&
      (last(decoded) === undefined ? last(result) === undefined : isSame(last(decoded)!, last(result)!)),
    "decoding gives another result"
  )
  check(AsyncResult.isAsyncResult(last(decoded) ?? decoded), "the last success isn't a result")
  if (decoded._tag === "Failure" && result._tag === "Failure") {
    const isError = (cause: Cause.Cause<string>) => Cause.hasFails(cause)
    check(isError(decoded.cause) === isError(result.cause), "decoding gives another cause")
  }
}

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0
