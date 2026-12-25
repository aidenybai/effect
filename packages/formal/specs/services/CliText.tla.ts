// @mutant cli/CliOutput.ts :: const padding = Math.max(0, width - actualLength) => const padding = Math.max(0, width - s.length)
// @mutant cli/TerminalCapabilities.ts :: canColor: !isPresent(input.noColor) && ( => canColor: (
// @mutant cli/CliOutput.ts :: length += graphemeWidth(segment) => length += segment.length
import * as CliOutput from "effect/cli/CliOutput"
import type { HelpDoc } from "effect/cli/HelpDoc"
import * as TerminalCapabilities from "effect/cli/TerminalCapabilities"
import * as ConfigProvider from "effect/ConfigProvider"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Option from "effect/Option"
import * as Stdio from "effect/Stdio"
import { check, World } from "../../src/World.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

type Text = "" | "a" | "é" | "e\u0301" | "字" | "👍" | "👨‍👩‍👧" | "🇫🇷" | "\u001B[1m" | "\u001B[0m"

const widths: Record<Text, number> = {
  "": 0,
  "a": 1,
  "é": 1,
  "e\u0301": 1,
  "字": 2,
  "👍": 2,
  "👨‍👩‍👧": 2,
  "🇫🇷": 2,
  "\u001B[1m": 0,
  "\u001B[0m": 0
}

/** Widths add up: a style takes no room, a wide sign two columns, and signs that make one letter count as one. */
export const measures = (first: Text, second: Text, third: Text) => {
  const text = first + second + third
  check(CliOutput.displayWidth(text) === widths[first] + widths[second] + widths[third], JSON.stringify(text))
}

type Name = "a" | "force" | "字字" | "👍"

/** The descriptions of flags start in one column, whatever the names are made of. */
export const alignsHelp = (first: Name, second: Name, hasAlias: boolean, colors: boolean) => {
  const flags = [first, second].map((name, index) => ({
    name: `${name}${index}`,
    aliases: hasAlias && index === 0 ? ["x"] : [],
    type: "boolean",
    description: Option.some(`about-${index}`),
    required: false
  }))
  const doc = { description: "d", usage: "app", flags, globalFlags: [], annotations: Context.empty() }
  const help = CliOutput.defaultFormatter({ colors }).formatHelpDoc(doc as unknown as HelpDoc)
  const columns = help.split("\n").flatMap((line) => {
    const index = line.indexOf("about-")
    return index === -1 ? [] : [CliOutput.displayWidth(line.slice(0, index))]
  })
  check(columns.length === 2 && columns[0] === columns[1], `${columns.join()} ${JSON.stringify(help)}`)
}

/** `NO_COLOR` wins over `FORCE_COLOR`, which wins over the terminal. A dumb terminal can't do anything. */
export const detects = (
  noColor: "unset" | "empty" | "1",
  forceColor: "unset" | "0" | "false" | "1",
  isDumb: boolean,
  hasInput: boolean,
  hasOutput: boolean
) => {
  const world = new World()
  const env = {
    ...(noColor === "unset" ? {} : { NO_COLOR: noColor === "empty" ? "" : noColor }),
    ...(forceColor === "unset" ? {} : { FORCE_COLOR: forceColor }),
    TERM: isDumb ? "dumb" : "xterm"
  }
  const found = world.sync(
    Effect.service(TerminalCapabilities.TerminalCapabilities).pipe(
      Effect.provide(TerminalCapabilities.layer),
      Effect.provide(Stdio.layerTest({
        stdinIsTerminal: Effect.succeed(hasInput),
        stdoutIsTerminal: Effect.succeed(hasOutput)
      })),
      Effect.provideService(ConfigProvider.ConfigProvider, ConfigProvider.fromEnv({ env }))
    )
  )
  check(found.canColor === (!isDumb && noColor !== "1" && (forceColor === "1" || hasOutput)), "color")
  check(found.canAnimate === (!isDumb && hasOutput), "animation")
  check(found.canPrompt === (!isDumb && hasInput && hasOutput), "prompts")
}
