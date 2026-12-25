// @heap 10000
// @mutant ConfigProvider.ts :: f(transform(path)) => transform(f(path))
// @mutant ConfigProvider.ts :: const length = Math.max( => const length = Math.min(
// @mutant ConfigProvider.ts :: makeOrElse(first.mapInput(f), second.mapInput(f)) => makeOrElse(first.mapInput(f), second)
import * as Config from "effect/Config"
import * as ConfigProvider from "effect/ConfigProvider"
import * as Effect from "effect/Effect"
import * as Schema from "effect/Schema"
import { check } from "../../src/World.ts"
import { show } from "./schemas.ts"

type Prefix = "none" | "string" | "path" | "twice"
type Source = "object" | "env"

const x = Config.Finite("x")

/** `nested` on the config and `nested` on the provider read the same place: the outer name comes first. */
export const nestedPrefixesThePath = (config: Prefix, provider: Prefix, source: Source) => {
  const names: Record<Prefix, ReadonlyArray<string>> = { none: [], string: ["a"], path: ["a", "b"], twice: ["b", "a"] }
  const full = [...names[provider], ...names[config], "x"]
  const root = source === "object"
    ? ConfigProvider.fromUnknown(full.reduceRight<unknown>((value, name) => ({ [name]: value }), 7))
    : ConfigProvider.fromEnv({ env: { [full.join("_")]: "7" } })
  const asConfig = {
    none: x,
    string: x.pipe(Config.nested("a")),
    path: Config.schema(Schema.Finite, ["a", "b", "x"]),
    twice: x.pipe(Config.nested("a"), Config.nested("b"))
  }[config]
  const asProvider = {
    none: root,
    string: root.pipe(ConfigProvider.nested("a")),
    path: root.pipe(ConfigProvider.nested(["a", "b"])),
    twice: root.pipe(ConfigProvider.nested("a"), ConfigProvider.nested("b"))
  }[provider]
  check(Effect.runSync(asConfig.parse(asProvider)) === 7, `${full.join(".")} has another value`)
}

type Value = "text" | "empty" | "record" | "list" | "none"
const values: Record<Value, unknown> = { text: "t", empty: "", record: { k: "1" }, list: ["1", "2"], none: undefined }
const has = (value: Value) => value !== "none" && value !== "empty"

/** The first provider wins where it has a node, and later transformations reach both of them. */
export const orElseIsPerPath = (a: Value, b: Value, change: "none" | "nested" | "upper") => {
  const make = (name: string, value: Value) =>
    ConfigProvider.fromUnknown({ [name]: values[value], A: { a: values[value] } })
  const key = change === "upper" ? "K_K" : "a"
  const [first, second] = [make(key, a), make(key, b)]
  const wrap = change === "none"
    ? (provider: ConfigProvider.ConfigProvider) => provider
    : change === "nested"
    ? ConfigProvider.nested("A")
    : ConfigProvider.constantCase
  const path = [change === "upper" ? "kK" : "a"]
  const load = (provider: ConfigProvider.ConfigProvider) => show(Effect.runSync(provider.load(path)))
  const both = load(wrap(ConfigProvider.orElse(first, second)))
  check(both === load(wrap(has(a) ? first : second)), "the wrong provider answers")
  check(both === load(ConfigProvider.orElse(wrap(first), wrap(second))), "a transformation doesn't distribute")
  check((both === "undefined") === !(has(a) || has(b)), "a node is lost")
}

type Variable = "A" | "A_B" | "A_0" | "A_2" | "A_B_C" | "A_"
const variables: ReadonlyArray<Variable> = ["A", "A_B", "A_0", "A_2", "A_B_C", "A_"]

/** A variable is found at each way to cut its name at `_`, and the children of a node are what its names tell. */
export const environmentIsATree = (one: Variable, two: Variable, three: Variable, keepEmpty: boolean) => {
  const env = { [one]: "1", [two]: "", [three]: "3" } as Record<string, string>
  const provider = ConfigProvider.fromEnv({ env, preserveEmptyStrings: keepEmpty })
  const load = (path: ReadonlyArray<string>) => Effect.runSync(provider.load(path))
  for (const name of variables) {
    const segments = name.split("_")
    const value = env[name] === "" && !keepEmpty ? undefined : env[name]
    check(load([name])?.value === value, `${name} isn't at its own name`)
    check(load(segments)?.value === value, `${name} isn't at its segments`)
    const under = Object.keys(env).filter((other) => other.startsWith(`${name}_`))
    const children = new Set(under.map((other) => other.slice(name.length + 1).split("_")[0]))
    const node = load(segments)
    if (children.size === 0) {
      check(node?._tag === (value === undefined ? undefined : "Value"), `${name} isn't a value`)
    } else if ([...children].every((child) => /^\d+$/.test(child))) {
      check(
        node?._tag === "Array" && node.length === Math.max(...[...children].map(Number)) + 1,
        `${name} isn't an array`
      )
    } else {
      check(
        node?._tag === "Record" && show([...node.keys].sort()) === show([...children].sort()),
        `${name} has other keys`
      )
    }
  }
}

/** The lines of a `.env` file say what the same record says. */
export const dotEnvIsARecord = (quote: "" | "'" | "\"", value: "a" | "a b" | "a#b" | "", exported: boolean) => {
  if (quote === "" && value === "a#b") return
  const line = `${exported ? "export " : ""}KEY=${quote}${value}${quote} # note`
  for (const eol of ["\n", "\r\n"]) {
    const provider = ConfigProvider.fromDotEnvContents(`${eol}# KEY=no${eol}${line}${eol}LAST=\${KEY}`, {
      expandVariables: true,
      preserveEmptyStrings: true
    })
    check(Effect.runSync(provider.load(["KEY"]))?.value === value, `${line} gives another value`)
    check(Effect.runSync(provider.load(["LAST"]))?.value === value, "an expansion gives another value")
  }
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
