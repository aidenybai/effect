// @mutant cli/Param.ts :: while (currentArgs.length > 0 && count < maxValue) { => while (currentArgs.length > 1 && count < maxValue) {
// @mutant cli/Param.ts :: if (Predicate.isNotUndefined(options?.max) && count > options.max) { => if (Predicate.isNotUndefined(options?.max) && count > options.max + 1) {
// @mutant cli/Primitive.ts :: const separator = value.indexOf("=") => const separator = value.lastIndexOf("=")
import * as Argument from "effect/cli/Argument"
import * as Command from "effect/cli/Command"
import * as Flag from "effect/cli/Flag"
import * as Effect from "effect/Effect"
import { check, World } from "../../src/World.ts"
import { environment } from "./cliSupport.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

/** `between` takes a count in its bounds and no other. */
export const counts = (min: 0 | 1 | 2, more: 0 | 1, given: 0 | 1 | 2 | 3 | 4, isFlag: boolean) => {
  const world = new World()
  const max = min + more
  let got: ReadonlyArray<string> | undefined = undefined as ReadonlyArray<string> | undefined
  const values = Array.from({ length: given }, (_, index) => `v${index}`)
  const command = isFlag
    ? Command.make(
      "tool",
      { x: Flag.String("x").pipe(Flag.between(min, max)) },
      ({ x }) => Effect.sync(() => (got = x))
    )
    : Command.make(
      "tool",
      { x: Argument.String("x").pipe(Argument.between(min, max)) },
      ({ x }) => Effect.sync(() => (got = x))
    )
  world.syncExit(
    Command.runWith(command, { version: "1" })(isFlag ? values.flatMap((value) => ["--x", value]) : values).pipe(
      Effect.provide(environment)
    )
  )
  const isInBounds = given >= min && given <= max
  check(got?.join() === (isInBounds ? values.join() : undefined), `${given} of ${min} to ${max}: ${got?.join()}`)
}

/** `key=value` splits at the first `=`, a later pair wins, and a pair needs both sides. */
export const pairs = (first: "a=1" | "b=1" | "a=1=2" | "a=" | "=1" | "a", second: "a=2" | "c=3") => {
  const world = new World()
  let got: Record<string, string> | undefined = undefined as Record<string, string> | undefined
  const command = Command.make("tool", { env: Flag.KeyValuePair("env") }, ({ env }) => Effect.sync(() => (got = env)))
  world.syncExit(
    Command.runWith(command, { version: "1" })(["--env", first, "--env", second]).pipe(Effect.provide(environment))
  )
  const isPair = first !== "a=" && first !== "=1" && first !== "a"
  const wanted = isPair
    ? Object.fromEntries([first, second].map((pair) => [pair[0], pair.slice(2)]))
    : undefined
  check(JSON.stringify(got) === JSON.stringify(wanted), `${JSON.stringify(got)} is ${JSON.stringify(wanted)}`)
}

/** The words go to the command that they name, with the flags that belong to it. */
export const picksSubcommand = (word: "add" | "a" | "remove" | "x", isFlagFirst: boolean) => {
  const world = new World()
  let got = ""
  const add = Command.make("add", { id: Argument.String("id") }, ({ id }) =>
    Effect.sync(() => {
      got = `add ${id}`
    })).pipe(Command.withAlias("a"))
  const remove = Command.make("remove", { id: Argument.String("id") }, ({ id }) =>
    Effect.sync(() => {
      got = `remove ${id}`
    }))
  const tool = Command.make("tool").pipe(
    Command.withSharedFlags({ dry: Flag.Boolean("dry").pipe(Flag.withDefault(false)) }),
    Command.withSubcommands([add, remove])
  )
  const args = isFlagFirst ? ["--dry", word, "1"] : [word, "1", "--dry"]
  world.syncExit(Command.runWith(tool, { version: "1" })(args).pipe(Effect.provide(environment)))
  check(got === (word === "x" ? "" : `${word === "a" ? "add" : word} 1`), `${args.join(" ")}: ${got}`)
}
