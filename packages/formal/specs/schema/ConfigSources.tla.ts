// @mutant ConfigProvider.ts :: (expanded || interpolate(defaultValue, parsed, seen)) => (expanded + interpolate(defaultValue, parsed, seen))
// @mutant ConfigProvider.ts :: if (match.index > 0 && envValue[match.index - 1] === "\\") continue => if (match.index < 0) continue
// @mutant ConfigProvider.ts :: isNotFound(fileCause) && isNotFound(dirCause) => isNotFound(fileCause) || isNotFound(dirCause)
import * as ConfigProvider from "effect/ConfigProvider"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as FileSystem from "effect/FileSystem"
import * as Path from "effect/Path"
import * as PlatformError from "effect/PlatformError"
import { check } from "../../src/World.ts"

const describe = (exit: Exit.Exit<ConfigProvider.Node | undefined, ConfigProvider.SourceError>): string => {
  if (Exit.isFailure(exit)) return "error"
  const node = exit.value
  if (node === undefined) return "missing"
  if (node._tag === "Value") return `value ${node.value}`
  return node._tag === "Record" ? `record ${[...node.keys].sort()}` : `array ${node.length}`
}

const load = (provider: ConfigProvider.ConfigProvider, ...path: ReadonlyArray<string>) =>
  describe(Effect.runSyncExit(provider.load(path)))

type Reference = "$A" | "${A}" | "${B:-d}" | "${E:-d}" | "${N:-${A}}" | "\\$A" | "$C" | "text"

const texts: Record<Reference, string> = {
  $A: "one",
  "${A}": "one",
  "${B:-d}": "$A",
  "${E:-d}": "d",
  "${N:-${A}}": "one",
  "\\$A": "$A",
  // C refers to the variable itself, so it's empty there.
  $C: "",
  text: "text"
}

/**
 * A reference gives its variable or its default, and what it gives isn't expanded again. A `}` right after a
 * reference without braces is left out: see `repros/undecided/schema-dotenv-brace.ts`.
 */
export const referencesExpandOnce = (first: Reference, second: Reference, separator: "/" | "-", isOn: boolean) => {
  const provider = ConfigProvider.fromDotEnvContents(
    `A=one\nB=\\$A\nE=\nC=$V\nV=${first}${separator}${second}`,
    { expandVariables: isOn }
  )
  const expected = isOn ? `${texts[first]}${separator}${texts[second]}` : `${first}${separator}${second}`
  check(load(provider, "V") === `value ${expected}`, `${first}${separator}${second} gives ${load(provider, "V")}`)
}

type Entry = "file" | "spaces" | "empty" | "folder" | "none" | "denied" | "hidden"

/** Provides a layer, which changes caches of Effect: tla-ts has to see that the law changes something. */
let folders = 0

const errorOf = (tag: "NotFound" | "PermissionDenied" | "BadResource") =>
  PlatformError.systemError({ _tag: tag, module: "FileSystem", method: "read" })

/** A file is a value, a folder is a record of its names, nothing is missing, and another failure is an error. */
export const foldersAreATree = (entry: Entry, isDeep: boolean, preserveEmptyStrings: boolean) => {
  folders++
  const root = "/etc/app"
  const target = isDeep ? `${root}/a/b` : `${root}/a`
  const fs = FileSystem.makeNoop({
    readFileString: (path) => {
      if (path !== target) return Effect.fail(errorOf("NotFound"))
      if (entry === "file") return Effect.succeed("x\n")
      if (entry === "spaces" || entry === "empty") return Effect.succeed(entry === "empty" ? "" : " \n")
      return Effect.fail(
        errorOf(
          entry === "none" || entry === "hidden" ? "NotFound" : entry === "denied" ? "PermissionDenied" : "BadResource"
        )
      )
    },
    readDirectory: (path) =>
      path === target && entry === "folder"
        ? Effect.succeed(["y", "z"])
        : Effect.fail(errorOf(path === target && entry !== "none" ? "BadResource" : "NotFound"))
  })
  const provider = Effect.runSync(
    ConfigProvider.fromDir({ rootPath: root, preserveEmptyStrings }).pipe(
      Effect.provideService(FileSystem.FileSystem, fs),
      Effect.provide(Path.layer)
    )
  )
  const expected: Record<Entry, string> = {
    file: "value x",
    spaces: preserveEmptyStrings ? "value " : "missing",
    empty: preserveEmptyStrings ? "value " : "missing",
    folder: "record y,z",
    none: "missing",
    denied: "error",
    hidden: "error"
  }
  const actual = isDeep ? load(provider, "a", "b") : load(provider, "a")
  check(actual === expected[entry], `${entry} is ${actual}`)
}

/** `fromDotEnv` reads the file at the path, as `fromDotEnvContents` reads its text. */
export const filesAreRead = (path: "default" | "own.env", isThere: boolean) => {
  const fs = FileSystem.makeNoop({
    readFileString: (name) => isThere ? Effect.succeed(`FILE=${name}`) : Effect.fail(errorOf("NotFound"))
  })
  const exit = Effect.runSyncExit(
    ConfigProvider.fromDotEnv(path === "default" ? undefined : { path }).pipe(
      Effect.provideService(FileSystem.FileSystem, fs)
    )
  )
  check(Exit.isSuccess(exit) === isThere, "a missing file isn't an error")
  if (Exit.isSuccess(exit)) {
    check(load(exit.value, "FILE") === `value ${path === "default" ? ".env" : path}`, "reads another file")
  }
}

/** A layer replaces the provider, and an added one is asked after it, or before it on request. */
export const layersHaveAnOrder = (kind: "layer" | "added" | "primary", key: "both" | "old" | "new" | "none") => {
  const make = (name: string) => ConfigProvider.fromUnknown({ both: name, [name]: name })
  const layer = kind === "layer"
    ? ConfigProvider.layer(make("new"))
    : ConfigProvider.layerAdd(make("new"), { asPrimary: kind === "primary" })
  const provider = Effect.runSync(
    Effect.service(ConfigProvider.ConfigProvider).pipe(
      Effect.provide(layer),
      Effect.provideService(ConfigProvider.ConfigProvider, make("old"))
    )
  )
  const expected = {
    both: `value ${kind === "added" ? "old" : "new"}`,
    old: kind === "layer" ? "missing" : "value old",
    new: "value new",
    none: "missing"
  }
  check(load(provider, key) === expected[key], `${key} is ${load(provider, key)}`)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
