// @heap 10000
// @mutant SchemaAST.ts :: if (options.errors !== "all" || check.aborted) { => if (options.errors !== "all") {
// @mutant SchemaAST.ts :: if (s.out && s.successes) { => if (false) {
// @mutant SchemaGetter.ts :: const filtered = Option.filter(o, Predicate.isNotUndefined) => const filtered = o
import * as Effect from "effect/Effect"
import * as Option from "effect/Option"
import * as Schema from "effect/Schema"
import { check } from "../../src/World.ts"
import { attempt, build, inputs, type Leaf, leaves, show } from "./schemas.ts"

type Field =
  | "required"
  | "optionalKey"
  | "optional"
  | "defaultKey"
  | "default"
  | "defaultTypeKey"
  | "defaultType"
  | "omitted"
  | "constructorDefault"

const fields: Record<Field, () => Schema.Struct.Fields[string]> = {
  required: () => Schema.FiniteFromString,
  optionalKey: () => Schema.optionalKey(Schema.FiniteFromString),
  optional: () => Schema.optional(Schema.FiniteFromString),
  defaultKey: () => Schema.FiniteFromString.pipe(Schema.withDecodingDefaultKey(Effect.succeed("7"))),
  default: () => Schema.FiniteFromString.pipe(Schema.withDecodingDefault(Effect.succeed("7"))),
  defaultTypeKey: () => Schema.FiniteFromString.pipe(Schema.withDecodingDefaultTypeKey(Effect.succeed(7))),
  defaultType: () => Schema.FiniteFromString.pipe(Schema.withDecodingDefaultType(Effect.succeed(7))),
  omitted: () =>
    Schema.FiniteFromString.pipe(
      Schema.withDecodingDefaultKey(Effect.succeed("7"), { encodingStrategy: "omit" })
    ),
  constructorDefault: () => Schema.FiniteFromString.pipe(Schema.withConstructorDefault(Effect.succeed(7)))
}

/** What a field can be in the input: nothing, or a value. */
type Slot = Option.Option<unknown>

const slots: ReadonlyArray<Slot> = [Option.none(), ...[undefined, null, "1", "x", 1].map(Option.some)]

/** The table of SCHEMA.md: the decoded field, or a failure. */
const decoded = (field: Field, slot: Slot): Slot | "fails" => {
  if (Option.isSome(slot) && slot.value === "1") return Option.some(1)
  const isMissing = Option.isNone(slot)
  if (!isMissing && slot.value !== undefined) return "fails"
  switch (field) {
    case "optionalKey":
      return isMissing ? slot : "fails"
    case "optional":
      return slot
    case "defaultKey":
    case "defaultTypeKey":
    case "omitted":
      return isMissing ? Option.some(7) : "fails"
    case "default":
    case "defaultType":
      return Option.some(7)
    default:
      return "fails"
  }
}

/** The constructor takes decoded values, and a default also replaces `undefined`. */
const made = (field: Field, slot: Slot): Slot | "fails" => {
  if (Option.isSome(slot) && slot.value === 1) return slot
  const isMissing = Option.isNone(slot)
  if (!isMissing && slot.value !== undefined) return "fails"
  if (field === "constructorDefault") return Option.some(7)
  return field === "optional" || (field === "optionalKey" && isMissing) ? slot : "fails"
}

const object = (entries: ReadonlyArray<readonly [string, Slot]>) =>
  Object.fromEntries(entries.flatMap(([key, slot]) => Option.isSome(slot) ? [[key, slot.value]] : []))

/** The outcomes that the table allows: which of two failing keys is reported isn't promised. */
const expected = (entries: ReadonlyArray<readonly [string, Slot | "fails"]>): ReadonlyArray<string> => {
  const failures = entries.filter((entry) => entry[1] === "fails")
  return failures.length > 0
    ? failures.map(([key]) => `fails at ${key}`)
    : [show(object(entries as ReadonlyArray<readonly [string, Slot]>))]
}

/** The value, or the first key that fails. */
const outcome = (run: () => unknown): string => {
  const text = attempt(run)
  const failure = /\n {2}at \["(\w)"\]$/.exec(text)
  return failure === null ? text : `fails at ${failure[1]}`
}

export const fieldsFollowTheTable = (first: Field, second: Field, isRenamed: boolean) => {
  const plain = Schema.Struct({ a: fields[first](), b: fields[second]() })
  const schema: Schema.Codec<any, any> = isRenamed ? plain.pipe(Schema.encodeKeys({ a: "c" })) as any : plain as any
  const key = isRenamed ? "c" : "a"
  for (const a of slots) {
    for (const b of slots) {
      const input = object([[key, a], ["b", b]])
      const result = expected([["a", decoded(first, a)], ["b", decoded(second, b)]])
      const actual = outcome(() => Schema.decodeUnknownSync(schema)(input)).replace("at c", "at a")
      check(result.includes(actual), `${show(input)} gives ${actual}, not ${result}`)

      const props = object([["a", a], ["b", b]])
      const constructed = expected([["a", made(first, a)], ["b", made(second, b)]])
      const make = outcome(() => (plain as any).make(props))
      check(constructed.includes(make), `make of ${show(props)} gives ${make}, not ${constructed}`)

      if (actual.startsWith("fails")) continue
      const value = Schema.decodeUnknownSync(schema)(input)
      const encode = (field: Field, name: "a" | "b"): Slot =>
        field === "omitted" || !(name in value)
          ? Option.none()
          : Option.some(value[name] === undefined ? undefined : String(value[name]))
      const encoded = show(Schema.encodeUnknownSync(schema)(value))
      const target = [[key, encode(first, "a")], ["b", encode(second, "b")]] as const
      check(encoded === show(object(target)), `${show(value)} encodes to ${encoded}, not ${show(object(target))}`)
    }
  }
}

/** The first member that matches is used, and an exclusive union needs exactly one. */
export const unionsPickTheDocumentedMember = (first: Leaf, second: Leaf) => {
  const members = [leaves[first](), leaves[second]()]
  const anyOf = build("anyOf", first, second)
  const oneOf = build("oneOf", first, second)
  for (const input of inputs("anyOf")) {
    const matches = members.map((member) => Schema.decodeUnknownOption(member)(input)).filter(Option.isSome)
    const inclusive = Schema.decodeUnknownOption(anyOf)(input)
    const exclusive = Schema.decodeUnknownOption(oneOf)(input)
    const pick = (isPicked: boolean) => isPicked ? show(matches[0].value) : "none"
    const text = (option: Slot) => Option.isSome(option) ? show(option.value) : "none"
    check(text(inclusive) === pick(matches.length > 0), `the union of ${show(input)} picks ${text(inclusive)}`)
    check(
      text(exclusive) === pick(matches.length === 1),
      `the exclusive union of ${show(input)} picks ${text(exclusive)}`
    )
  }
}

/** The failing filters in order: all of them, or up to the first one, or up to the first that aborts. */
export const checksAreRespected = (
  text: "" | " " | "ab" | " abc ",
  aborts: "none" | "first" | "second",
  options: "default" | "all" | "disabled",
  isGrouped: boolean
) => {
  const filters = [
    { name: "short", passes: text.length >= 2 },
    { name: "spaces", passes: text === text.trim() },
    { name: "long", passes: text.length <= 3 }
  ]
  const isAborting = (index: number) => aborts === "first" && index === 0 || aborts === "second" && index === 1
  const [short, spaces, long] = filters.map(({ name, passes }, index) => {
    const filter = Schema.makeFilter<string>(() => passes || name)
    return isAborting(index) ? filter.abort() : filter
  })
  const schema = isGrouped
    ? Schema.String.check(Schema.makeFilterGroup([short, spaces]), long)
    : Schema.String.check(short, spaces, long)
  const failing = options === "disabled" ? [] : filters.flatMap(({ passes }, index) => passes ? [] : [index])
  const stop = options === "all" ? failing.findIndex(isAborting) : 0
  const reported = (stop === -1 ? failing : failing.slice(0, stop + 1)).map((index) => filters[index].name)
  const result = attempt(() =>
    Schema.decodeUnknownSync(schema)(text, {
      errors: options === "all" ? "all" : "first",
      disableChecks: options === "disabled"
    })
  )
  const target = reported.length === 0 ? show(text) : `throws ${reported.join("\n")}`
  check(result === target, `gives ${result}, not ${target}`)
  if (options !== "disabled") check(Schema.is(schema)(text) === (failing.length === 0), "is disagrees with the filters")
}

/** Unexpected keys are dropped, or fail on request, however deep they are. */
export const unexpectedKeys = (outer: boolean, inner: boolean, isStrict: boolean) => {
  const schema = Schema.Struct({ a: Schema.Struct({ b: Schema.String }) })
  const input = { a: { b: "x", ...(inner ? { z: 1 } : {}) }, ...(outer ? { z: 1 } : {}) }
  const result = attempt(() =>
    Schema.decodeUnknownSync(schema)(input, { onExcessProperty: isStrict ? "error" : "ignore" })
  )
  const fails = isStrict && (outer || inner)
  check(fails ? result.startsWith("throws ") : result === `{a:{b:"x"}}`, `gives ${result}`)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
