// @heap 10000
// @mutant observability/OtlpResource.ts :: value >= -int64Bound && value < int64Bound => value >= -int64Bound && value <= int64Bound
// @mutant observability/OtlpResource.ts :: Number.isSafeInteger(value) ? value : String(BigInt(value)) => value
// @mutant observability/OtlpSerialization.ts :: if (typeof value === "number" && !Number.isFinite(value)) return String(value) => if (typeof value !== typeof value) return String(value)
// @mutant observability/OtlpResource.ts :: Schema.UndefinedOr(Schema.String), "OTEL_SERVICE_NAME" => Schema.UndefinedOr(Schema.String), "OTEL_NAME"
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that write text.
import "./utf8.ts"
import * as ConfigProvider from "effect/ConfigProvider"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as OtlpResource from "effect/observability/OtlpResource"
import * as OtlpSerialization from "effect/observability/OtlpSerialization"
import { check } from "../../src/World.ts"

type Value =
  | "text"
  | "int"
  | "negative"
  | "maxSafe"
  | "unsafe"
  | "minInt64"
  | "overInt64"
  | "fraction"
  | "NaN"
  | "Infinity"
  | "-Infinity"
  | "bigint"
  | "maxBigint"
  | "overBigint"
  | "true"
  | "false"
  | "null"
  | "undefined"
  | "record"

const values: Record<Value, unknown> = {
  text: "null",
  int: 3,
  negative: -3,
  maxSafe: 2 ** 53 - 1,
  unsafe: 2 ** 53 + 2,
  minInt64: -(2 ** 63),
  overInt64: 2 ** 63,
  fraction: 1.5,
  NaN,
  Infinity,
  "-Infinity": -Infinity,
  bigint: BigInt(7),
  maxBigint: BigInt("9223372036854775807"),
  overBigint: BigInt("9223372036854775808"),
  true: true,
  false: false,
  null: null,
  undefined,
  record: { a: 1 }
}

/** Reads an attribute of OTLP/JSON, where 64-bit integers may be text and special doubles are text. */
const readBack = (value: any): string => {
  const [kind] = Object.keys(value)
  switch (kind) {
    case "stringValue":
      return `text ${value.stringValue}`
    case "boolValue":
      return `bool ${value.boolValue}`
    case "doubleValue":
      return `double ${Number(value.doubleValue)}`
    case "intValue": {
      const int = BigInt(value.intValue)
      check(BigInt.asIntN(64, int) === int, `${int} has more than 64 bits`)
      check(typeof value.intValue === "string" || Number.isSafeInteger(value.intValue), `${int} may be rounded`)
      return `int ${int}`
    }
    default:
      return `list ${value.arrayValue.values.map(readBack)}`
  }
}

const meaningOf = (name: Value): string => {
  const value = values[name]
  switch (typeof value) {
    case "string":
      return `text ${value}`
    case "boolean":
      return `bool ${value}`
    case "bigint":
      return name === "overBigint" ? `text ${value}` : `int ${value}`
    case "number":
      return Number.isInteger(value) && name !== "overInt64" ? `int ${BigInt(value)}` : `double ${value}`
    default:
      return name === "record" ? "text {\"a\":1}" : `text ${value}`
  }
}

/** What a collector reads from the JSON is the value that the program set, alone and in a list. */
export const attributesSurviveJson = (first: Value, second: Value) => {
  const attribute = (key: string, value: unknown) => ({ key, value: OtlpResource.unknownToAttributeValue(value) })
  const attributes = [attribute("a", values[first]), attribute("b", [values[first], values[second], []])]
  const serialization = Effect.runSync(
    Effect.provide(Effect.service(OtlpSerialization.OtlpSerialization), OtlpSerialization.layerJson)
  )
  const body: any = serialization.traces({ attributes } as any)
  check(body.contentType === "application/json", `the content type is ${body.contentType}`)
  const [one, list] = JSON.parse(new TextDecoder().decode(body.body)).attributes
  check(readBack(one.value) === meaningOf(first), `${first} reads as ${readBack(one.value)}`)
  const expected = `list ${[meaningOf(first), meaningOf(second), "list "]}`
  check(readBack(list.value) === expected, `the list reads as ${readBack(list.value)}`)
}

type Place = "none" | "option" | "attribute" | "variable" | "resourceVariable"

/** The options come before the attributes, those before `OTEL_SERVICE_NAME`, and that before the resource variable. */
export const resourcesHaveOneName = (
  hasOption: boolean,
  hasAttribute: boolean,
  hasVariable: boolean,
  hasResourceVariable: boolean,
  field: "name" | "version"
) => {
  const Field = field === "name" ? "serviceName" : "serviceVersion"
  const env = {
    ...(field === "version" ? { OTEL_SERVICE_NAME: "app" } : {}),
    ...(hasVariable ? { [`OTEL_SERVICE_${field.toUpperCase()}`]: "variable" } : {}),
    OTEL_RESOURCE_ATTRIBUTES: `a=x%2Cy,b=env${hasResourceVariable ? `,service.${field}=resourceVariable` : ""}`
  }
  const options = {
    ...(hasOption ? { [Field]: "option" } : {}),
    attributes: { b: "own", ...(hasAttribute ? { [`service.${field}`]: "attribute" } : {}) }
  }
  const exit = Effect.runSyncExit(Effect.provideService(
    OtlpResource.fromConfig(options),
    ConfigProvider.ConfigProvider,
    ConfigProvider.fromEnv({ env })
  ))
  const place: Place = hasOption
    ? "option"
    : hasAttribute
    ? "attribute"
    : hasVariable
    ? "variable"
    : hasResourceVariable
    ? "resourceVariable"
    : "none"
  check(Exit.isSuccess(exit) === (place !== "none" || field === "version"), "only a missing name is an error")
  if (Exit.isFailure(exit)) return
  const { attributes } = exit.value
  const all = (key: string) => attributes.filter((other) => other.key === key).map(({ value }) => value.stringValue)
  check(
    all(`service.${field}`).join() === (place === "none" ? "" : place),
    `the ${field} is ${all(`service.${field}`)}`
  )
  check(all("a").join() === "x,y" && all("b").join() === "own", "another attribute is wrong")
  check(all("telemetry.sdk.name").join() === "effect", "the SDK isn't named")
  const name = field === "version" ? "app" : place
  check(OtlpResource.serviceNameUnsafe(exit.value) === name, "serviceNameUnsafe gives another name")
}

/** A resource without a name has none to give. */
export const missingNamesThrow = (name: "" | "app" | "none") => {
  const resource = OtlpResource.make(name === "none" ? {} : { serviceName: name })
  let result: string | undefined
  try {
    result = OtlpResource.serviceNameUnsafe(resource)
  } catch {
    result = undefined
  }
  check(result === (name === "app" ? "app" : undefined), `gives ${result}`)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
