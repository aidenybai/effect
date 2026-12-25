// @heap 10000
// @mutant internal/schema/cause.ts :: issue ??= reason.error => return reason.error
// @mutant SchemaParser.ts :: overrides ? { ...options, ...overrides } : options => options
// @mutant SchemaParser.ts :: ? { ...options.parseOptions, disableChecks: true } => ? { ...options.parseOptions }
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import * as Schema from "effect/Schema"
import * as SchemaIssue from "effect/SchemaIssue"
import * as SchemaParser from "effect/SchemaParser"
import * as SchemaTransformation from "effect/SchemaTransformation"
import { check } from "../../src/World.ts"

type Outcome = "ok" | "issue" | "defect" | "interrupt" | "issueAndDefect" | "async"

const issue = new SchemaIssue.InvalidValue({ message: "no" })

const run = (outcome: Outcome): Effect.Effect<string, SchemaIssue.Issue> => {
  switch (outcome) {
    case "ok":
      return Effect.succeed("out")
    case "issue":
      return Effect.fail(issue)
    case "defect":
      return Effect.die("boom")
    case "interrupt":
      return Effect.interrupt
    case "issueAndDefect":
      return Effect.failCause(Cause.combine(Cause.fail(issue), Cause.die("boom")))
    case "async":
      return Effect.callback<string>(() => {})
  }
}

const transform = (outcome: Outcome) =>
  Schema.String.pipe(Schema.decodeTo(
    Schema.String,
    SchemaTransformation.transformEffect({ decode: () => run(outcome), encode: () => run(outcome) })
  ))

/** What a call returns, or the kind of what it throws. */
const settle = (evaluate: () => unknown): string => {
  try {
    return `returns ${String(evaluate())}`
  } catch (error) {
    return SchemaIssue.isIssue((error as Error).cause) ? "throws the issue" : "throws a defect"
  }
}

/** All adapters report issues as failures, and nothing else as one. */
export const adaptersAgree = (
  outcome: Outcome,
  direction: "decode" | "encode",
  isUnknown: boolean,
  kind: "text" | "number"
) => {
  const input: any = kind === "text" ? "a" : 1
  // A value that isn't a string fails before the transformation runs.
  const actual = kind === "text" ? outcome : "issue"
  const schema = transform(outcome)
  const P = SchemaParser
  const adapters = direction === "decode"
    ? isUnknown
      ? [P.decodeUnknownExit, P.decodeUnknownOption, P.decodeUnknownResult, P.decodeUnknownSync]
      : [P.decodeExit, P.decodeOption, P.decodeResult, P.decodeSync]
    : isUnknown
    ? [P.encodeUnknownExit, P.encodeUnknownOption, P.encodeUnknownResult, P.encodeUnknownSync]
    : [P.encodeExit, P.encodeOption, P.encodeResult, P.encodeSync]
  const [asExit, asOption, asResult, asSync] = adapters.map((adapter) => (adapter as any)(schema))
  const exit: Exit.Exit<string, SchemaIssue.Issue> = asExit(input)
  check(Exit.isSuccess(exit) === (actual === "ok"), "the exit differs")
  if (Exit.isFailure(exit)) {
    const hasIssue = Option.isSome(Cause.findErrorOption(exit.cause))
    check(hasIssue === (actual === "issue" || actual === "issueAndDefect"), "the cause of the exit differs")
    check(!hasIssue || SchemaIssue.isIssue(Option.getOrThrow(Cause.findErrorOption(exit.cause))), "not an issue")
  }
  const isPure = actual === "issue"
  const option = settle(() => Option.match(asOption(input), { onNone: () => "none", onSome: (value) => value }))
  check(option === (actual === "ok" ? "returns out" : isPure ? "returns none" : "throws a defect"), `Option ${option}`)
  const result = settle(() =>
    Result.match(asResult(input), {
      onFailure: (error) => SchemaIssue.isIssue(error) ? "issue" : "other",
      onSuccess: (value) => value
    })
  )
  check(result === (actual === "ok" ? "returns out" : isPure ? "returns issue" : "throws a defect"), `Result ${result}`)
  const sync = settle(() => asSync(input))
  check(sync === (actual === "ok" ? "returns out" : isPure ? "throws the issue" : "throws a defect"), `Sync ${sync}`)
}

const long = Schema.String.check(Schema.isMinLength(2))
const Pair = Schema.Struct({ a: long, b: long.pipe(Schema.withConstructorDefault(Effect.succeed("bb"))) })

type Text = "aa" | "a" | "number" | "undefined"

/** `is`, `asserts` and the constructors accept the same values, and constructors fill in defaults. */
export const guardsAndConstructorsAgree = (first: Text, last: Text | "missing", isUnchecked: boolean) => {
  const read = (text: string) => text === "number" ? 1 : text === "undefined" ? undefined : text
  const [a, b] = [read(first), read(last)]
  const input: any = b === "missing" ? { a } : { a, b }
  const isLong = (value: unknown) => typeof value === "string" && value.length > 1
  const isText = (value: unknown) => typeof value === "string"
  const isValid = isLong(a) && isLong(b === "missing" ? undefined : b)
  check(SchemaParser.is(Pair)(input) === isValid, "is differs")
  const asserted = settle(() => SchemaParser.asserts(Pair, input))
  check(asserted === (isValid ? "returns undefined" : "throws the issue"), `asserts ${asserted}`)
  const accepts = isUnchecked ? isText : isLong
  const second = b === "missing" || b === undefined ? "bb" : b
  const isMade = accepts(a) && accepts(second)
  const options = isUnchecked ? { disableChecks: true } : undefined
  const show = (value: any) => `${value.a},${value.b}`
  const made = settle(() => show(SchemaParser.make(Pair)(input, options)))
  const expected = `returns ${a},${second}`
  check(made === (isMade ? expected : "throws the issue"), `make ${made}`)
  const option = settle(() =>
    Option.match(SchemaParser.makeOption(Pair)(input, options), { onNone: () => "none", onSome: show })
  )
  check(option === (isMade ? expected : "returns none"), `makeOption ${option}`)
  const exit = Effect.runSyncExit(SchemaParser.makeEffect(Pair)(input, options))
  check(Exit.isSuccess(exit) === isMade, "makeEffect differs")
  if (Exit.isSuccess(exit)) check(`returns ${show(exit.value)}` === expected, "makeEffect gives another value")
}

/** Options of a call replace the ones of the adapter. */
export const callsOverrideOptions = (
  outer: "none" | "first" | "all",
  inner: "none" | "first" | "all",
  adapter: "exit" | "result" | "sync" | "effect"
) => {
  const optionsOf = (errors: "none" | "first" | "all") => errors === "none" ? undefined : { errors }
  const [first, second] = [optionsOf(outer), optionsOf(inner)]
  const input = { a: 1, b: 2 }
  let failure: unknown
  if (adapter === "sync") {
    try {
      SchemaParser.decodeUnknownSync(Pair, first)(input, second)
    } catch (error) {
      failure = (error as Error).cause
    }
  } else if (adapter === "result") {
    failure = Result.getOrThrow(Result.flip(SchemaParser.decodeUnknownResult(Pair, first)(input, second)))
  } else {
    const exit = adapter === "exit"
      ? SchemaParser.decodeUnknownExit(Pair, first)(input, second)
      : Effect.runSyncExit(SchemaParser.decodeUnknownEffect(Pair, first)(input, second))
    failure = Exit.isFailure(exit) ? Option.getOrThrow(Cause.findErrorOption(exit.cause)) : undefined
  }
  const lines = SchemaIssue.defaultFormatter(failure as SchemaIssue.Issue).split("at [").length - 1
  const isAll = (inner === "none" ? outer : inner) === "all"
  check(lines === (isAll ? 2 : 1), `${lines} errors`)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
