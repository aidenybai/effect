// @mutant cli/CommandSpec.ts :: required: !state.omittable, => required: state.omittable,
// @mutant cli/CommandSpec.ts :: if (path.length === 0 || path[0] !== root.name) return undefined => if (path.length === 0) return undefined
// @mutant cli/CommandSpec.ts :: for (let index = 0; index < lineage.length - 1; index++) { => for (let index = 1; index < lineage.length - 1; index++) {
import * as Argument from "effect/cli/Argument"
import * as Command from "effect/cli/Command"
import * as CommandSpec from "effect/cli/CommandSpec"
import * as Flag from "effect/cli/Flag"
import * as GlobalFlag from "effect/cli/GlobalFlag"
import * as Effect from "effect/Effect"
import * as Option from "effect/Option"
import { check, World } from "../../src/World.ts"
import { environment } from "./cliSupport.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

type Kind = "plain" | "optional" | "default" | "atLeast0" | "atLeast1" | "atMost1" | "between"

const flagOf = (kind: Kind): Flag.Flag<unknown> => {
  const flag = Flag.String("x")
  switch (kind) {
    case "plain":
      return flag
    case "optional":
      return Flag.optional(flag)
    case "default":
      return Flag.withDefault(flag, "d")
    case "atLeast0":
      return Flag.atLeast(flag, 0)
    case "atLeast1":
      return Flag.atLeast(flag, 1)
    case "atMost1":
      return Flag.atMost(flag, 1)
    case "between":
      return Flag.between(flag, 1, 2)
  }
}

const argumentOf = (kind: Kind): Argument.Argument<unknown> => {
  const argument = Argument.String("x")
  switch (kind) {
    case "plain":
      return argument
    case "optional":
      return Argument.optional(argument)
    case "default":
      return Argument.withDefault(argument, "d")
    case "atLeast0":
      return Argument.atLeast(argument, 0)
    case "atLeast1":
      return Argument.atLeast(argument, 1)
    case "atMost1":
      return Argument.atMost(argument, 1)
    case "between":
      return Argument.between(argument, 1, 2)
  }
}

/** A flag or an argument is described as required exactly when the command doesn't run without it. */
export const describesRequired = (kind: Kind, isFlag: boolean) => {
  const world = new World()
  let hasRun = false
  const handler = () =>
    Effect.sync(() => {
      hasRun = true
    })
  const command = isFlag
    ? Command.make("tool", { x: flagOf(kind) }, handler)
    : Command.make("tool", { x: argumentOf(kind) }, handler)
  world.syncExit(Command.runWith(command, { version: "1" })([]).pipe(Effect.provide(environment)))
  const spec = Option.getOrThrow(CommandSpec.resolve(command, ["tool"], { builtIns: [] }))
  const described = isFlag ? spec.flags[0] : spec.arguments[0]
  check(described.name === "x" && described.required === !hasRun, `${kind}: ${described.required}, runs: ${hasRun}`)
}

const child = Command.make("child", { own: Flag.optional(Flag.String("own")) }, () => Effect.void)
const parent = Command.make("tool").pipe(
  Command.withSharedFlags({
    shared: Flag.optional(Flag.String("shared"))
  }),
  Command.withSubcommands([child])
)

/** Only the names of a command lead to it, and it has its own flags and the shared ones of its parent. */
export const resolves = (first: "tool" | "child" | "x", second: "none" | "child" | "tool") => {
  const path = second === "none" ? [first] : [first, second]
  const spec = Option.getOrUndefined(CommandSpec.resolve(parent, path, { builtIns: [] }))
  const isThere = first === "tool" && second !== "tool"
  check((spec !== undefined) === isThere, path.join(" "))
  if (spec === undefined) return
  check(spec.name === path[path.length - 1], spec.name)
  const flags = spec.flags.map((flag) => `${flag.name} ${flag.scope._tag}`).join()
  check(second === "child" ? flags === "own Local,shared Inherited" : !flags.includes("Inherited"), flags)
}

/** A global action runs in place of the handler, and a global setting reaches the handler of a subcommand. */
export const runsGlobals = (isAction: boolean, isGiven: boolean, isAfter: boolean) => {
  const world = new World()
  const seen: Array<string> = []
  const setting = GlobalFlag.Setting("mode")({ flag: Flag.String("mode").pipe(Flag.withDefault("none")) })
  const action = GlobalFlag.Action({
    flag: Flag.Boolean("act").pipe(Flag.withDefault(false)),
    run: (_, { commandPath }) => Effect.sync(() => void seen.push(`act ${commandPath.join(" ")}`))
  })
  const command = Command.make("tool").pipe(
    Command.withSubcommands([
      Command.make("child", {}, () => Effect.map(setting, (mode) => void seen.push(`child ${mode}`)))
    ]),
    Command.withGlobalFlags([setting, action])
  )
  const flag = !isGiven ? [] : isAction ? ["--act"] : ["--mode", "fast"]
  world.syncExit(
    Command.runWith(command, { version: "1" })(isAfter ? ["child", ...flag] : [...flag, "child"]).pipe(
      Effect.provide(environment)
    )
  )
  const wanted = !isGiven ? "child none" : isAction ? "act tool child" : "child fast"
  check(seen.join() === wanted, `${seen.join()} is ${wanted}`)
}
