/** Small schemas of every shape, with inputs for them, for the laws on schemas. */
import * as Effect from "effect/Effect"
import * as Schema from "effect/Schema"
import * as SchemaIssue from "effect/SchemaIssue"

export type Leaf = "string" | "literals" | "undefined" | "min2" | "fromString" | "struct" | "pair" | "unknown" | "enum"

export const leaves: Record<Leaf, () => Schema.Codec<any, any>> = {
  string: () => Schema.String,
  literals: () => Schema.Literals([0, "aa"]),
  undefined: () => Schema.Undefined,
  min2: () => Schema.String.check(Schema.isMinLength(2)),
  fromString: () => Schema.FiniteFromString,
  struct: () => Schema.Struct({ a: Schema.optionalKey(Schema.String) }),
  pair: () => Schema.Struct({ a: Schema.String, z: Schema.Finite }),
  unknown: () => Schema.Unknown,
  enum: () => Schema.Enum({ One: 1, Text: "1" })
}

export type Shape = (typeof shapes)[number]

export const shapes = [
  "struct",
  "optional",
  "defaults",
  "proto",
  "checked",
  "rename",
  "class",
  "array",
  "nonEmpty",
  "tuple",
  "tupleRest",
  "record",
  "structRest",
  "anyOf",
  "oneOf",
  "tagged",
  "suspend"
] as const

/** Compilers write one decoder inline, unless a part of the schema has an encoding. */
export type Parts = "checked" | "nested" | "encoded"

export const parts: Record<Parts, readonly [Leaf, Leaf]> = {
  checked: ["min2", "undefined"],
  nested: ["struct", "pair"],
  encoded: ["fromString", "min2"]
}

const fewKeys = Schema.makeFilter((value: object) => Object.keys(value).length < 2 || "too many keys")

/** Each call makes new nodes, so compiling one schema doesn't compile another. */
export const build = (shape: Shape, first: Leaf, second: Leaf): Schema.Codec<any, any> => {
  const a = leaves[first]()
  const b = leaves[second]()
  switch (shape) {
    case "struct":
      return Schema.Struct({ a, b })
    case "optional":
      return Schema.Struct({ a: Schema.optionalKey(a), b: Schema.optional(b) })
    case "defaults":
      return Schema.Struct({
        a: (a as Schema.String).pipe(Schema.withConstructorDefault(Effect.succeed("aa"))),
        b: Schema.String.pipe(Schema.withDecodingDefaultKey(Effect.succeed("bb")))
      }) as any
    case "proto":
      return Schema.Struct({ ["__proto__"]: a, a: Schema.optionalKey(b) })
    case "checked":
      return Schema.Struct({ a, b: Schema.optionalKey(b) }).check(fewKeys)
    case "rename":
      return Schema.Struct({ a, b: Schema.optionalKey(b) }).pipe(Schema.encodeKeys({ a: "c" })) as any
    case "class":
      return class Shaped extends Schema.Class<any>("Shaped")({ a, b: Schema.optionalKey(b) }) {} as any
    case "array":
      return Schema.Array(a)
    case "nonEmpty":
      return Schema.NonEmptyArray(a)
    case "tuple":
      return Schema.Tuple([a, Schema.optionalKey(b)])
    case "tupleRest":
      return Schema.TupleWithRest(Schema.Tuple([a]), [Schema.String, b])
    case "record":
      return Schema.Record(Schema.String.check(Schema.isMinLength(2)), a)
    case "structRest":
      return Schema.StructWithRest(Schema.Struct({ a }), [Schema.Record(Schema.String, Schema.Unknown)])
    case "anyOf":
      return Schema.Union([a, b])
    case "oneOf":
      return Schema.Union([a, b], { mode: "oneOf" })
    case "tagged":
      return Schema.Union([Schema.TaggedStruct("A", { a }), Schema.TaggedStruct("B", { a: b })])
    case "suspend":
      return Schema.Struct({ a: Schema.suspend(() => a), b: Schema.optionalKey(Schema.Array(b)) })
  }
}

const values: ReadonlyArray<unknown> = ["", "aa", "1", "10", 0, -0, NaN, 1, undefined, null, {}, { a: "x" }, { a: 1 }, {
  a: "x",
  z: 1
}]

const withPrototype = (value: unknown): object => Object.create({ a: value })

const withOwnProto = (value: unknown): object =>
  Object.defineProperty({}, "__proto__", { value, enumerable: true, configurable: true, writable: true })

/** Inputs of the shape, and inputs that miss it by one key, item or type. */
export const inputs = (shape: Shape): ReadonlyArray<unknown> => {
  switch (shape) {
    case "anyOf":
    case "oneOf":
      return [...values, [], "a"]
    case "array":
    case "nonEmpty":
      return [[], {}, "aa", ...values.map((value) => [value]), ["10", 0], ["1", "x"], new Array(1)]
    case "tuple":
    case "tupleRest":
      return [
        [],
        {},
        null,
        ...values.map((value) => [value]),
        ...values.map((value) => ["10", value]),
        ["1", "x", "1"],
        ["1", 0, "aa"],
        ["10", "aa", "aa", 0]
      ]
    case "tagged":
      return [
        {},
        null,
        { _tag: "C", a: "aa" },
        { a: "aa" },
        ...values.map((a) => ({ _tag: "A", a })),
        ...values.map((a) => ({ _tag: "B", a, b: 1 })),
        { _tag: "A" }
      ]
    case "record":
      return [{}, [], null, ...values.map((value) => ({ aa: value })), { a: "aa" }, { aa: "10", bb: 0 }, {
        aa: "10",
        bb: "aa"
      }, withOwnProto("10")]
    case "proto":
      return [{}, null, ...values.map(withOwnProto), { a: "aa" }]
    case "rename":
      return [{}, null, ...values.map((c) => ({ c })), { a: "aa" }, { c: "10", a: "aa" }, { c: "10", b: "aa" }]
    default:
      return [
        {},
        [],
        null,
        "aa",
        ...values.map((a) => ({ a })),
        ...values.map((value) => ({ a: "10", b: value })),
        { b: "1", a: "1" },
        { a: 0, b: 0, c: 0 },
        { a: "1", b: ["1"] },
        withPrototype("10")
      ]
  }
}

/** A text that tells values apart: -0, NaN, missing keys, the order of keys, and prototypes. */
export const show = (value: unknown): string => {
  if (value === undefined) return "undefined"
  if (typeof value === "string") return JSON.stringify(value)
  if (typeof value === "number") return Object.is(value, -0) ? "-0" : String(value)
  if (typeof value !== "object" || value === null) return String(value)
  if (Array.isArray(value)) {
    return `[${Array.from(value, (item, index) => index in value ? show(item) : "hole").join(",")}]`
  }
  const prototype = Object.getPrototypeOf(value)
  const kind = prototype === Object.prototype ? "" : prototype === null ? "null " : `${prototype.constructor?.name} `
  return `${kind}{${Object.keys(value).map((key) => `${key}:${show((value as any)[key])}`).join(",")}}`
}

const format = SchemaIssue.makeFormatterDefault()

/** The value of a call, or the message it throws. */
export const attempt = (run: () => unknown): string => {
  try {
    return show(run())
  } catch (error) {
    // The constructor keeps the issue as the cause of a plain error.
    const { cause, message } = error as Error
    return `throws ${SchemaIssue.isIssue(cause) ? format(cause) : message}`
  }
}
