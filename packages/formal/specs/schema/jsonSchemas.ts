/** Decides JSON Schemas of the dialects of `effect/JsonSchema`, for the laws on its conversions. */

export type Dialect = "draft-04" | "draft-07" | "2020-12" | "openapi-3.0"

type Schema = Record<string, any> | boolean

const isObject = (value: unknown): value is Record<string, any> =>
  typeof value === "object" && value !== null && !Array.isArray(value)

const typeOf = (value: unknown) => value === null ? "null" : Array.isArray(value) ? "array" : typeof value

const isSame = (a: unknown, b: unknown): boolean => JSON.stringify(a) === JSON.stringify(b)

const find = (root: Schema, reference: string): Schema => {
  let node: any = root
  for (const token of reference.replace(/^#\/?/, "").split("/")) {
    if (token !== "") node = node?.[decodeURIComponent(token).replaceAll("~1", "/").replaceAll("~0", "~")]
  }
  if (node === undefined) throw new Error(`${reference} has no target in ${JSON.stringify(root)}`)
  return node
}

/** Whether the schema accepts the value, by the rules of its dialect. */
export const accepts = (dialect: Dialect, root: Schema, value: unknown, schema: Schema = root): boolean => {
  if (typeof schema === "boolean") return schema
  const holds = (inner: Schema, part: unknown = value) => accepts(dialect, root, part, inner)
  const isLatest = dialect === "2020-12"
  const { $ref } = schema
  // Siblings of a reference count since 2019-09.
  if (typeof $ref === "string") {
    if (!holds(find(root, $ref))) return false
    if (!isLatest) return true
  }
  if (dialect === "openapi-3.0" && value === null && typeof schema.type === "string") return schema.nullable === true
  if (schema.type !== undefined) {
    const types: ReadonlyArray<string> = Array.isArray(schema.type) ? schema.type : [schema.type]
    if (!types.some((type) => type === typeOf(value) || (type === "integer" && Number.isInteger(value)))) return false
  }
  if (schema.enum !== undefined && !schema.enum.some((item: unknown) => isSame(item, value))) return false
  if (dialect !== "draft-04" && "const" in schema && !isSame(schema.const, value)) return false
  if (typeof value === "number") {
    const isFlag = dialect === "draft-04" || dialect === "openapi-3.0"
    const { exclusiveMaximum, exclusiveMinimum, maximum, minimum } = schema
    if (minimum !== undefined && (isFlag && exclusiveMinimum === true ? value <= minimum : value < minimum)) {
      return false
    }
    if (maximum !== undefined && (isFlag && exclusiveMaximum === true ? value >= maximum : value > maximum)) {
      return false
    }
    if (!isFlag && exclusiveMinimum !== undefined && value <= exclusiveMinimum) return false
    if (!isFlag && exclusiveMaximum !== undefined && value >= exclusiveMaximum) return false
  }
  if (Array.isArray(value)) {
    const isTuple = !isLatest && Array.isArray(schema.items)
    const prefix: ReadonlyArray<Schema> = isTuple ? schema.items : isLatest ? schema.prefixItems ?? [] : []
    const rest: Schema = (isTuple ? schema.additionalItems : schema.items) ?? true
    if (!value.every((item, index) => holds(index < prefix.length ? prefix[index] : rest, item))) return false
    if (dialect !== "draft-04" && schema.contains !== undefined) {
      const count = value.filter((item) => holds(schema.contains, item)).length
      if (count < (isLatest ? schema.minContains ?? 1 : 1)) return false
      if (isLatest && schema.maxContains !== undefined && count > schema.maxContains) return false
    }
  }
  if (isObject(value)) {
    if ((schema.required ?? []).some((key: string) => !Object.hasOwn(value, key))) return false
    for (const key of Object.keys(value)) {
      const property = schema.properties?.[key] ?? schema.additionalProperties ?? true
      if (!holds(property, value[key])) return false
    }
    const dependencies = isLatest ? { ...schema.dependentRequired } : { ...schema.dependencies }
    for (
      const [key, dependency] of [...Object.entries(dependencies), ...Object.entries(schema.dependentSchemas ?? {})]
    ) {
      if (!Object.hasOwn(value, key)) continue
      if (Array.isArray(dependency)) {
        if (dependency.some((other) => !Object.hasOwn(value, other))) return false
      } else if (!holds(dependency as Schema)) return false
    }
  }
  if ((schema.allOf ?? []).some((inner: Schema) => !holds(inner))) return false
  if (schema.anyOf !== undefined && !schema.anyOf.some((inner: Schema) => holds(inner))) return false
  if (schema.oneOf !== undefined && schema.oneOf.filter((inner: Schema) => holds(inner)).length !== 1) return false
  if (schema.not !== undefined && holds(schema.not)) return false
  if (dialect !== "draft-04" && dialect !== "openapi-3.0" && schema.if !== undefined) {
    if (!holds(holds(schema.if) ? schema.then ?? true : schema.else ?? true)) return false
  }
  return true
}

/** JSON values that the keywords of the laws tell apart. */
export const samples: ReadonlyArray<unknown> = [
  null,
  "a",
  0,
  1,
  2,
  1.5,
  [],
  [1],
  ["a"],
  [1, "a"],
  [1, 1],
  ["a", 1],
  [1, "a", 2],
  [1, "a", "a"],
  {},
  { a: 1 },
  { a: "a" },
  { a: 1, b: "a" },
  { b: 1 },
  { a: { b: 1 } },
  { a: [1, "a"] }
]
