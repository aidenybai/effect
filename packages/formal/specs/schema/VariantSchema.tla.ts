// @heap 10000
// @mutant schema/VariantSchema.ts :: if (!keys.includes(variant)) { => if (keys.includes(variant)) {
// @mutant schema/VariantSchema.ts :: const cache = Object.hasOwn(self, cacheKey) ? self[cacheKey]! : (self[cacheKey] = Object.create(null)) => const cache = self[cacheKey] ? self[cacheKey]! : (self[cacheKey] = Object.create(null))
// @mutant schema/VariantSchema.ts :: if (schema !== undefined) { => if (schema !== value) {
import * as Exit from "effect/Exit"
import * as Schema from "effect/Schema"
import * as VariantSchema from "effect/schema/VariantSchema"
import { check } from "../../src/World.ts"

type Variant = "a" | "b" | "c"

const variants = ["a", "b", "c"] as const

type Kind = "schema" | "field" | "only" | "except" | "undefined" | "noSchema" | "evolved" | "evolvedField" | "nested"

/** The variants that have a field of the kind, by the documentation. */
const presence: Record<Kind, string> = {
  schema: "abc",
  field: "ab",
  only: "bc",
  except: "ac",
  undefined: "",
  noSchema: "b",
  evolved: "abc",
  evolvedField: "ab",
  nested: "abc"
}

// Extraction caches its results in the structs, so each law makes its own ones.
const makeTools = () => VariantSchema.make({ variants, defaultVariant: "a" })

const makeField = (tools: ReturnType<typeof makeTools>, kind: Kind): any => {
  switch (kind) {
    case "schema":
      return Schema.String
    case "field":
      return tools.Field({ a: Schema.String, b: Schema.Number })
    case "only":
      return tools.FieldOnly(["b", "c"])(Schema.String)
    case "except":
      return tools.FieldExcept(["b"])(Schema.String)
    case "undefined":
      return undefined
    case "noSchema":
      return tools.Field({ a: undefined, b: Schema.String })
    case "evolved":
      return tools.fieldEvolve(Schema.String, { b: () => Schema.Number })
    case "evolvedField":
      return tools.fieldEvolve(tools.Field({ a: Schema.String, b: Schema.String }), { b: () => Schema.Number })
    case "nested":
      return tools.Struct({ x: tools.FieldOnly(["a"])(Schema.String), y: Schema.Number })
  }
}

const accepts = (schema: unknown, value: unknown) =>
  Exit.isSuccess(Schema.decodeUnknownExit(schema as Schema.Codec<any, any>)(value, { onExcessProperty: "error" }))

/** The schema of a field of the kind, as text. */
const describe = (kind: Kind, schema: any): string => {
  if (kind === "nested") return Object.keys(schema.fields).join()
  return accepts(schema, "s") ? "string" : accepts(schema, 1) ? "number" : "other"
}

const expectedAt = (kind: Kind, variant: Variant): string => {
  if (kind === "nested") return variant === "a" ? "x,y" : "y"
  return variant === "b" && (kind === "field" || kind === "evolved" || kind === "evolvedField") ? "number" : "string"
}

const checkFields = (schema: any, variant: Variant, kinds: Record<string, Kind>) => {
  const expected = Object.keys(kinds).filter((key) => presence[kinds[key]].includes(variant))
  check(Object.keys(schema.fields).join() === expected.join(), `${variant} has ${Object.keys(schema.fields)}`)
  for (const key of expected) {
    const actual = describe(kinds[key], schema.fields[key])
    check(actual === expectedAt(kinds[key], variant), `${key} of ${variant} is ${actual}`)
  }
}

/** A struct, a class and an extension have in each variant the fields of the variant, in their order. */
export const variantsHaveTheirFields = (first: Kind, second: Kind, form: "struct" | "class" | "extended") => {
  const tools = makeTools()
  const [k, l] = [makeField(tools, first), makeField(tools, second)]
  const kinds = { k: first, l: second }
  if (form === "struct") {
    const struct = tools.Struct({ k, l } as any)
    for (const variant of variants) {
      const extracted = tools.extract(struct, variant)
      checkFields(extracted, variant, kinds)
      check(tools.extract(struct, variant) === extracted, "extracts another schema")
    }
    check(VariantSchema.fields(struct as any).k === k, "fields gives another field")
    return
  }
  const Base: any = (tools.Class as any)("Base")(form === "class" ? { k, l } : { k })
  // Reading the variants of the base first would show a cache that both share.
  for (const variant of variants) {
    checkFields(Base[variant], variant, form === "class" ? kinds : { k: first })
    checkFields(tools.extract(Base, variant), variant, form === "class" ? kinds : { k: first })
  }
  const Model: any = form === "class" ? Base : Base.extend("Extended")({ l })
  checkFields(Model, "a", kinds)
  for (const variant of variants) {
    checkFields(Model[variant], variant, kinds)
    checkFields(tools.extract(Model, variant), variant, kinds)
  }
  check(tools.extract(Model, "a") === Model, "the default variant of a class isn't the class")
  check(VariantSchema.isStruct(Model) && !VariantSchema.isField(Model), "a class isn't a struct of variants")
}

/** A union accepts in each variant the values of the members in it. */
export const unionsHaveTheVariants = (first: "schema" | "only" | "except", second: "schema" | "only" | "except") => {
  const tools = makeTools()
  const members = [tools.Struct({ k: makeField(tools, first) }), tools.Struct({ l: makeField(tools, second) })]
  const union: any = tools.Union(members as any)
  for (const variant of variants) {
    const byMember = (value: unknown) => members.some((member) => accepts(tools.extract(member as any, variant), value))
    for (const value of [{ k: "s" }, { l: "s" }, { k: 1 }, { k: "s", l: "s" }, {}]) {
      check(accepts(union[variant], value) === byMember(value), `${variant} differs at ${JSON.stringify(value)}`)
      if (variant === "a") check(accepts(union, value) === byMember(value), "the default variant differs")
    }
  }
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
