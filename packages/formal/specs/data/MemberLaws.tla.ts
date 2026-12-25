// @mutant PlatformError.ts :: this.pathOrDescriptor !== undefined ? => this.pathOrDescriptor ?
// @mutant PlatformError.ts :: if ("cause" in reason) { => if (!("cause" in reason)) {
// @mutant internal/matcher.ts :: _[field].startsWith(pattern) => _[field].endsWith(pattern)
// @mutant BigDecimal.ts :: if (value !== bigint0 && value % bigint10 === bigint0) { => if (value % bigint10 === bigint0) {
// @mutant Version.ts :: currentVersion = version => currentVersion = ""
// @mutant internal/effect.ts :: causePrettyErrors<E>(cause).map(renderPrettyError).join("\n") => causePrettyErrors<E>(cause).map(renderPrettyError).join("")
import * as BigDecimal from "effect/BigDecimal"
import * as Cause from "effect/Cause"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Equal from "effect/Equal"
import * as Equivalence from "effect/Equivalence"
import * as Exit from "effect/Exit"
import * as Filter from "effect/Filter"
import * as Hash from "effect/Hash"
import * as Match from "effect/Match"
import * as Option from "effect/Option"
import * as Order from "effect/Order"
import * as Ordering from "effect/Ordering"
import * as Pipeable from "effect/Pipeable"
import * as PlatformError from "effect/PlatformError"
import * as Redactable from "effect/Redactable"
import * as Result from "effect/Result"
import * as String from "effect/String"
import * as Unify from "effect/Unify"
import * as Version from "effect/Version"
import { check, World } from "../../src/World.ts"
import { forgetLastMatch } from "./Caches.ts"

forgetLastMatch()

const throws = (f: () => unknown): unknown => {
  try {
    f()
  } catch (error) {
    return error
  }
}

const platformErrors = () => {
  const system = { _tag: "NotFound", module: "FileSystem", method: "open" } as const
  const messages: ReadonlyArray<readonly [PlatformError.PlatformError, string]> = [
    [PlatformError.systemError(system), "NotFound: FileSystem.open"],
    [PlatformError.systemError({ ...system, pathOrDescriptor: "/a" }), "NotFound: FileSystem.open (/a)"],
    [PlatformError.systemError({ ...system, pathOrDescriptor: 0 }), "NotFound: FileSystem.open (0)"],
    [PlatformError.systemError({ ...system, description: "gone" }), "NotFound: FileSystem.open: gone"],
    [
      PlatformError.systemError({ ...system, description: "gone", pathOrDescriptor: 3 }),
      "NotFound: FileSystem.open (3): gone"
    ],
    [PlatformError.badArgument({ module: "Path", method: "join" }), "Path.join"],
    [PlatformError.badArgument({ module: "Path", method: "join", description: "empty" }), "Path.join: empty"]
  ]
  for (const [error, message] of messages) {
    check(error.message === message && error.reason.message === message, "the message says what failed, and where")
    check(error._tag === "PlatformError" && error instanceof Error, "one tag for every reason")
    check(PlatformError.isPlatformError(error) && !PlatformError.isPlatformError(error.reason), "isPlatformError")
    check(!("cause" in error), "no cause without one")
  }
  check(
    messages[0][0].reason._tag === "NotFound" && messages[5][0].reason._tag === "BadArgument",
    "the reason has its own"
  )
  const cause = new Error("cause")
  check(PlatformError.systemError({ ...system, cause }).cause === cause, "the cause of the reason is the cause")
  check(PlatformError.badArgument({ module: "a", method: "b", cause }).cause === cause, "for both reasons")
  const failed = new World().syncExit(Effect.fail(messages[0][0]))
  check(Exit.isFailure(failed) && Cause.squash(failed.cause) === messages[0][0], "an effect fails with it")
}

const versions = () => {
  const before = Version.getCurrentVersion()
  check(/^\d+\.\d+\.\d+/.test(before), "a version at first")
  Version.setCurrentVersion("1.2.3")
  check(Version.getCurrentVersion() === "1.2.3", "then the one that is set")
  Version.setCurrentVersion(before)
  forgetLastMatch()
}

const causes = () => {
  class Name extends Context.Service<Name, string>()("MemberLaws/Name") {}
  const cause = Cause.combine(Cause.fail("first"), Cause.die("second"))
  const annotated = Cause.annotate(cause, Context.make(Name, "a"))
  for (const reason of annotated.reasons) {
    check(Context.get(Cause.reasonAnnotations(reason) as Context.Context<any>, Name) === "a", "reasonAnnotations")
  }
  for (const reason of cause.reasons) check(Cause.reasonAnnotations(reason).mapUnsafe.size === 0, "none at first")
  const errors = Cause.prettyErrors(cause)
  check(Cause.pretty(cause) === errors.map((error) => error.stack).join("\n"), "pretty joins the stacks")
  check(Cause.pretty(Cause.empty) === "", "and is empty for no reason")
  const failed = new World().syncExit(Cause.done(3))
  check(Exit.isFailure(failed) && Equal.equals(failed.cause, Cause.fail(Cause.Done(3))), "done fails with Done")
  const world = new World()
  const fiber = world.fork(Effect.never)
  const error = new Cause.AsyncFiberError(fiber)
  check(Cause.isAsyncFiberError(error) && error.fiber === fiber, "AsyncFiberError keeps its fiber")
  check(!Cause.isAsyncFiberError(new Cause.TimeoutError()) && !Cause.isAsyncFiberError(undefined), "isAsyncFiberError")
  const frame = { name: "f", stack: () => undefined, parent: undefined }
  for (const key of [Cause.StackTrace, Cause.InterruptorStackTrace]) {
    const context = Context.make(key as Context.Key<any, any>, frame)
    const [reason] = Cause.annotate(Cause.interrupt(1), context).reasons
    check(Context.getOrUndefined(Cause.reasonAnnotations(reason), key as Context.Key<any, any>) === frame, key.key)
  }
}

interface Shape {
  readonly kind: "a" | "a.b" | "b"
}
const discriminators = () => {
  const kinds: ReadonlyArray<Shape["kind"]> = ["a", "a.b", "b"]
  for (const kind of kinds) {
    const self: Shape = { kind }
    const one = Match.type<any>().pipe(
      (Match.discriminator("kind") as any)("a", "b", (_: Shape) => _.kind),
      Match.orElse(() => "other") as any
    ) as (self: Shape) => string
    check(one(self) === (kind === "a.b" ? "other" : kind), "discriminator takes the exact values")
    const prefix = Match.type<any>().pipe(
      (Match.discriminatorStartsWith("kind") as any)("a", (_: Shape) => _.kind),
      Match.orElse(() => "other") as any
    ) as (self: Shape) => string
    check(prefix(self) === (kind === "b" ? "other" : kind), "discriminatorStartsWith takes a prefix")
    const each = Match.type<any>().pipe(
      (Match.discriminators("kind") as any)({ a: () => 1, b: () => 2 }),
      Match.orElse(() => 3) as any
    ) as (self: Shape) => number
    check(each(self) === (kind === "a" ? 1 : kind === "b" ? 2 : 3), "discriminators takes the handler of the value")
  }
}

const texts = () => {
  const configs = { "api-v2 xml": "API_V2_XML", field2value: "FIELD2VALUE", FIELD2VALUE: "FIELD2_VALUE" }
  check(String.configCase("api-v2 xml") === configs["api-v2 xml"], "configCase keeps v2")
  check(String.configCase("field2value") === configs.field2value, "configCase doesn't split at a digit")
  check(
    String.configCase("userName") === "USER_NAME" && String.configCase("HTTPServer") === "HTTP_SERVER",
    "camel case"
  )
  const options = { delimiter: "+", transform: (part: string, index: number) => `${index}${part}` }
  check(String.noCase("a-b c", options) === "0a+1b+2c" && String.noCase(options)("a-b c") === "0a+1b+2c", "noCase")
  check(String.noCase("-", options) === "" || String.noCase("--") === "", "a text without a word")
  check(
    String.noCase("a1b", { splitRegExp: /(1)(b)/g, stripRegExp: /x/g, delimiter: "." }) === "a1.b",
    "own expressions"
  )
  check(Option.getOrUndefined(String.match("ab", /b/))?.index === 1 && Option.isNone(String.match(/c/)("ab")), "match")
  const all = [...String.matchAll("aba", /a/g)]
  check(all.map((match) => match.index).join() === "0,2" && [...String.matchAll(/c/g)("a")].length === 0, "matchAll")
  check(String.normalize()("e\u0301") === "\u00e9" && String.normalize("NFD")("\u00e9") === "e\u0301", "normalize")
  check(String.substring("abc", 1) === "bc" && String.substring(1, 2)("abc") === "b", "substring")
  check(
    String.search("abc", /c/).pipe(Option.getOrUndefined) === 2 && Option.isNone(String.search("d")("abc")),
    "search"
  )
  check(String.replace("aa", "a", "b") === "ba" && String.replace(/a/g, "b")("aa") === "bb", "replace")
  check(String.toUpperCase("a\u00df") === "ASS" && String.toLowerCase("A\u00c9") === "a\u00e9", "upper and lower case")
  check(
    String.toLocaleUpperCase("tr")("i") === "\u0130" && String.toLocaleLowerCase("tr")("I") === "\u0131",
    "for a locale"
  )
  forgetLastMatch()
}

const decimals = () => {
  const self = BigDecimal.make(BigInt(-12345), 3)
  const digits = [[-2, 0], [-1, -1], [0, -2], [1, -3], [2, -4], [3, -5], [4, 0]] as const
  for (const [scale, digit] of digits) {
    check(BigDecimal.digitAt(self, scale) === BigInt(digit), `digitAt ${scale}`)
    check(BigDecimal.digitAt(scale)(self) === BigInt(digit), `digitAt ${scale}, piped`)
  }
  for (const value of [0, 1, -7, 10, 100, 101]) {
    const error = throws(() => BigDecimal.makeNormalizedUnsafe(BigInt(value), 1))
    check(
      (error instanceof RangeError) === (value === 10 || value === 100),
      "makeNormalizedUnsafe refuses a zero at the end"
    )
  }
}

const comparisons = () => {
  const equals = Equal.asEquivalence<unknown>()
  check(equals({ a: [1] }, { a: [1] }) && !equals({ a: [1] }, { a: [2] }), "asEquivalence is equals")
  let asked = 0
  const never = Equivalence.make<{ readonly n: number }>(() => {
    asked++
    return false
  })
  const all = Equivalence.combineAll(
    new Set([never, never, Equivalence.make<{ readonly n: number }>(() => check(false, "stops") as any)])
  )
  const [one, two] = [{ n: 1 }, { n: 1 }]
  check(!all(one, two) && asked === 1, "combineAll stops at the first one that says no")
  check(all(one, one), "every equivalence is reflexive")
  check(Equivalence.combineAll<number>([])(1, 2), "no equivalence takes all")
  const reducer = Equivalence.makeReducer<number>()
  const isSameSign = Equivalence.mapInput(Equivalence.Boolean, (n: number) => n > 0)
  for (const [a, b] of [[1, 2], [-1, 2], [2, 2]]) {
    const isSame = isSameSign(a, b)
    check(reducer.combine(reducer.initialValue, isSameSign)(a, b) === isSame, "the first value of makeReducer")
    check(reducer.combineAll([isSameSign, Equivalence.Number])(a, b) === (a === b), "makeReducer needs both")
  }
  const byLength = Order.make<string>((a, b) => a.length < b.length ? -1 : a.length > b.length ? 1 : 0)
  check(byLength("a", "bb") === -1 && byLength("aa", "b") === 1 && byLength("a", "b") === 0, "Order.make")
  let same = 0
  Order.make<object>(() => ++same as any)(one, one)
  check(same === 0, "a value is equal to itself")
  for (const ordering of [-1, 0, 1] as const) {
    const options = { onLessThan: () => -1, onEqual: () => 0, onGreaterThan: () => 1 }
    check(
      Ordering.match(ordering, options) === ordering && Ordering.match(options)(ordering) === ordering,
      "Ordering.match"
    )
  }
}

const hashes = () => {
  check(Hash.combine(1, 2) === Hash.combine(2)(1) && Hash.combine(1, 2) !== Hash.combine(2, 1), "the order matters")
  check(Hash.string("ab") === Hash.hash("ab") && Hash.string("ab") !== Hash.string("ba"), "the hash of a text")
  const own = { [Hash.symbol]: () => 5 }
  check(Hash.isHash(own) && Hash.hash(own) === 5, "isHash")
  check(
    !Hash.isHash({ [Hash.symbol]: 5 }) && !Hash.isHash(null) && !Hash.isHash({}),
    "a key without a function isn't one"
  )
}

const small = () => {
  const world = new World()
  const filter = Filter.makeEffect((n: number) => Effect.succeed(n > 0 ? Result.succeed(n) : Result.fail("low")))
  check(Equal.equals(world.sync(filter(1)), Result.succeed(1)), "makeEffect passes")
  check(Equal.equals(world.sync(filter(0)), Result.fail("low")), "or fails")
  class Seen extends Context.Service<Seen, number>()("MemberLaws/Seen") {}
  const secret = {
    [Redactable.symbolRedactable]: (context: Context.Context<never>) => Context.getOrElse(context, Seen, () => 0)
  }
  check(Redactable.getRedacted(secret) === 0, "getRedacted gives an empty context outside of a fiber")
  const inside = Effect.sync(() => Redactable.getRedacted(secret))
  check(world.sync(Effect.provideService(inside, Seen, 1)) === 1, "and the context of the fiber inside")
  const pipe = function(this: unknown, ..._: ReadonlyArray<(n: any) => unknown>) {
    return Pipeable.pipeArguments(this, arguments)
  }
  check(
    pipe.call(1) === 1 && pipe.call(1, (n: number) => n + 1, (n: number) => n * 3) === 6,
    "pipeArguments goes from left to right"
  )
  check(Unify.unify(secret) === secret, "unify gives its argument")
  check(Object.keys(Option.getOrThrow(Option.Do)).length === 0, "Option.Do starts empty")
  check(Object.keys(Result.getOrThrow(Result.Do)).length === 0, "Result.Do too")
}

const cases: ReadonlyArray<() => void> = [
  platformErrors,
  versions,
  causes,
  discriminators,
  texts,
  decimals,
  comparisons,
  hashes,
  small
]
let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
