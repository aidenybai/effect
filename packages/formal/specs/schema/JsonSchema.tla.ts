// @mutant JsonSchema.ts :: context.schema(additionalItems, "additionalItems", "items") => true
// @mutant JsonSchema.ts :: { not: convertBranch("if", ["0", "not"]) }, => convertBranch("if", ["0", "not"]),
// @mutant JsonSchema.ts :: if (targetPath !== undefined) reference = relocateReference(value, targetPath) => if (targetPath === undefined) reference = value
// @mutant JsonSchema.ts :: while (usedKeys.has(candidate)) => while (false)
// @mutant JsonSchema.ts :: (boundKey === "minimum" ? bound > exclusive : bound < exclusive) => bound > exclusive
// oxlint-disable unicorn/no-thenable -- JSON Schema keyword
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that read URLs.
import "./url.ts"
import * as JsonSchema from "effect/JsonSchema"
import { check } from "../../src/World.ts"
import { accepts, type Dialect, samples } from "./jsonSchemas.ts"

type Json = JsonSchema.JsonSchema

const number = { type: "number" }
const string = { type: "string" }

/** The keywords that Draft-07 and Draft 2020-12 share. */
const common = {
  number,
  text: string,
  const: { const: 1 },
  enum: { enum: [1, "a", null] },
  bounds: { type: "number", minimum: 0, exclusiveMaximum: 2 },
  bothBounds: { minimum: 1, exclusiveMinimum: 0, maximum: 2, exclusiveMaximum: 2 },
  strictBounds: { minimum: 1, exclusiveMinimum: 1, maximum: 1, exclusiveMaximum: 2 },
  list: { type: "array", items: number },
  contains: { contains: string },
  record: { type: "object", properties: { a: number }, required: ["a"], additionalProperties: string },
  open: { type: "object", required: [] as Array<string> },
  never: { not: {} },
  ifThen: { if: { type: "number" }, then: { minimum: 1 } },
  ifElse: { if: { type: "number" }, else: { type: "array" } },
  ifThenElse: { if: { type: "number" }, then: { minimum: 1 }, else: { type: "string" } },
  allOfIf: { allOf: [{ minimum: 1 }], if: { type: "number" }, then: { maximum: 1 } }
} satisfies Record<string, Json>

type Common = keyof typeof common

const draft07 = {
  tuple: { items: [number, string] },
  closedTuple: { items: [number, string], additionalItems: number },
  dependencies: { dependencies: { a: ["b"], b: { required: ["a"] } } }
} satisfies Record<string, Json>

type Only07 = keyof typeof draft07

const latest = {
  tuple: { prefixItems: [number, string] },
  closedTuple: { prefixItems: [number, string], items: number },
  dependencies: { dependentRequired: { a: ["b"] }, dependentSchemas: { a: { properties: { b: string } } } },
  emptyEnum: { enum: [] as Array<unknown> },
  containsBounds: { contains: string, minContains: 1 }
} satisfies Record<string, Json>

type Only2020 = keyof typeof latest

type Place = "root" | "property" | "item" | "anyOf" | "not" | "definition" | "chain"

/** The schema at a place, with the definitions of the dialect. */
const put = (place: Place, schema: Json, definitions: "definitions" | "$defs"): Json => {
  switch (place) {
    case "root":
      return schema
    case "property":
      return { properties: { a: schema } }
    case "item":
      return { items: schema }
    case "anyOf":
      return { anyOf: [{ type: "string" }, schema] }
    case "not":
      return { not: schema }
    case "definition":
      return { properties: { a: { $ref: `#/${definitions}/D` } }, [definitions]: { D: schema } }
    case "chain":
      return { $ref: `#/${definitions}/A~1B`, [definitions]: { D: schema, "A/B": { $ref: `#/${definitions}/D` } } }
  }
}

/** A document as one schema of its dialect. */
const whole = (document: JsonSchema.Document<any>, definitions: "definitions" | "$defs"): Json => ({
  ...document.schema,
  ...(Object.keys(document.definitions).length > 0 ? { [definitions]: document.definitions } : {})
})

const agree = (from: Dialect, source: Json, to: Dialect, target: Json) => {
  for (const value of samples) {
    const expected = accepts(from, source, value)
    check(
      accepts(to, target, value) === expected,
      `${from} ${JSON.stringify(source)} ${expected ? "accepts" : "rejects"} ${JSON.stringify(value)}, ` +
        `unlike ${to} ${JSON.stringify(target)}`
    )
  }
}

/** The document accepts the values that the Draft-07 schema accepts, and going back to Draft-07 keeps them. */
export const draft07KeepsItsValues = (kind: Common | Only07, place: Place) => {
  const inner = kind in common ? common[kind as Common] : draft07[kind as Only07]
  const source = put(place, inner, "definitions")
  const document = JsonSchema.fromSchemaDraft07(source)
  agree("draft-07", source, "2020-12", whole(document, "$defs"))
  agree("draft-07", source, "draft-07", whole(JsonSchema.toDocumentDraft07(document), "definitions"))
}

/** Older drafts accept the values that the Draft 2020-12 document accepts. */
export const olderDraftsKeepTheValues = (kind: Common | Only2020, place: Place) => {
  const inner = kind in common ? common[kind as Common] : latest[kind as Only2020]
  const source = put(place, inner, "$defs")
  const document = JsonSchema.fromSchemaDraft2020_12(source)
  agree("2020-12", source, "draft-07", whole(JsonSchema.toDocumentDraft07(document), "definitions"))
  agree("2020-12", source, "draft-04", whole(JsonSchema.toDocumentDraft04(document), "definitions"))
}

const text = { type: "string" }
const branches = { if: number, then: text, else: text }

const holders = {
  prefixItems: { prefixItems: [text, number] },
  items: { items: text },
  itemsAfterPrefix: { prefixItems: [number], items: text },
  dependentSchemas: { dependentSchemas: { a: text } },
  contains: { contains: text },
  if: branches,
  then: branches,
  else: branches,
  thenOnly: { if: number, then: text },
  elseOnly: { if: number, else: text }
} satisfies Record<string, Json>

const pointers: Record<keyof typeof holders, string> = {
  prefixItems: "prefixItems/0",
  items: "items",
  itemsAfterPrefix: "items",
  dependentSchemas: "dependentSchemas/a",
  contains: "contains",
  if: "if",
  then: "then",
  else: "else",
  thenOnly: "then",
  elseOnly: "else"
}

/** A reference into a keyword that moves finds the schema at its new place. */
export const referencesFollowTheirTarget = (holder: keyof typeof holders, isNested: boolean) => {
  const source: Json = isNested
    ? { properties: { a: { $ref: `#/$defs/D/not/${pointers[holder]}` } }, $defs: { D: { not: holders[holder] } } }
    : { properties: { a: { $ref: `#/$defs/D/${pointers[holder]}` } }, $defs: { D: holders[holder] } }
  const document = JsonSchema.fromSchemaDraft2020_12(source)
  agree("2020-12", source, "draft-07", whole(JsonSchema.toDocumentDraft07(document), "definitions"))
  agree("2020-12", source, "draft-04", whole(JsonSchema.toDocumentDraft04(document), "definitions"))
}

type OpenApi = "nullable" | "nullableAllOf" | "exclusive" | "exclusiveOff" | "record" | "list"

const openApi: Record<OpenApi, Json> = {
  nullable: { type: "string", nullable: true },
  nullableAllOf: { nullable: true, allOf: [{ type: "string" }] },
  exclusive: { type: "number", minimum: 0, exclusiveMinimum: true, maximum: 2, exclusiveMaximum: true },
  exclusiveOff: { type: "number", minimum: 0, exclusiveMinimum: false, maximum: 1, exclusiveMaximum: false },
  record: { type: "object", properties: { a: { type: "number", nullable: true } }, additionalProperties: string },
  list: { type: "array", items: { type: "string", nullable: true } }
}

/** `nullable` and the boolean bounds of OpenAPI 3.0 keep their meaning, and components become definitions. */
export const openApi30KeepsItsValues = (kind: OpenApi, inComponent: boolean) => {
  const references: Array<string> = []
  const source = inComponent ? { $ref: "#/components/schemas/C" } : openApi[kind]
  const document = JsonSchema.fromSchemaOpenApi3_0(source, { onReference: (reference) => references.push(reference) })
  const component = JsonSchema.fromSchemaOpenApi3_0(openApi[kind])
  check(references.join() === (inComponent ? "#/components/schemas/C" : ""), `reports ${references}`)
  const target = inComponent ? { ...document.schema, $defs: { C: component.schema } } : whole(document, "$defs")
  for (const value of samples) {
    // Only `allOf` may allow null without a type, where the schema says `nullable`.
    const expected = kind === "nullableAllOf" && value === null || accepts("openapi-3.0", openApi[kind], value)
    check(
      accepts("2020-12", target, value) === expected,
      `${JSON.stringify(target)} differs at ${JSON.stringify(value)}`
    )
  }
}

type Name = "A" | "a b" | "a_b" | "a/b" | "a_b_1" | "" | "é" | "_" | "__proto__" | "a%b"

const escapeToken = (name: string) => encodeURIComponent(name.replaceAll("~", "~0").replaceAll("/", "~1"))

/** Components have valid and different keys, valid keys stay, and each reference finds its definition. */
export const componentsKeepTheirReferences = (a: Name, b: Name, c: Name) => {
  const names = [...new Set([a, b, c])]
  const definitions = Object.fromEntries(names.map((name, index) => [name, { const: index }]))
  const [first, ...others] = names.map((name) => ({ $ref: `#/$defs/${escapeToken(name)}` }))
  const result = JsonSchema.toMultiDocumentOpenApi3_1({
    dialect: "draft-2020-12",
    schemas: [first, ...others],
    definitions
  })
  const keys = Object.keys(result.definitions)
  check(keys.length === names.length, `${names.length} names become ${keys.length} keys`)
  check(keys.every((key) => /^[a-zA-Z0-9.\-_]+$/.test(key)), `a key of ${keys} is invalid`)
  for (const name of names) {
    if (/^[a-zA-Z0-9.\-_]+$/.test(name)) check(keys.includes(name), `the valid key ${name} is renamed`)
  }
  result.schemas.forEach((schema, index) => {
    const key = decodeURIComponent((schema.$ref as string).replace("#/components/schemas/", ""))
    check(result.definitions[key]?.const === index, `the name ${index} refers to ${key}`)
    const back = JsonSchema.fromSchemaOpenApi3_1(schema)
    check(back.schema.$ref === `#/$defs/${key}`, `goes back to ${back.schema.$ref}`)
  })
}
