// @mutant FileSystem.ts :: e.reason._tag === "NotFound" ? Effect.succeed(false) : Effect.fail(e) => Effect.succeed(false)
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Effect from "effect/Effect"
import * as FileSystem from "effect/FileSystem"
import * as PlatformError from "effect/PlatformError"
import { World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

type Outcome = "there" | "NotFound" | "PermissionDenied" | "BadArgument"

let asked: Outcome | "nothing" = "nothing"
let answer: "yes" | "no" | "problem" | "none" = "none"

const accessOf = (outcome: Outcome): Effect.Effect<void, PlatformError.PlatformError> => {
  if (outcome === "there") return Effect.void
  if (outcome === "BadArgument") {
    return Effect.fail(PlatformError.badArgument({ module: "FileSystem", method: "access" }))
  }
  return Effect.fail(PlatformError.systemError({ module: "FileSystem", method: "access", _tag: outcome }))
}

/** Asks for a file once. */
export const ask = (outcome: Outcome) => {
  if (asked !== "nothing") return
  asked = outcome
  const fileSystem = FileSystem.make({ access: () => accessOf(outcome) } as never)
  const exit = new World().syncExit(fileSystem.exists("f"))
  answer = exit._tag === "Failure" ? "problem" : exit.value ? "yes" : "no"
}

/** `exists` is false only for a file that isn't there. Any other problem isn't an answer. */
export const answersHonestly = () => {
  switch (asked) {
    case "nothing":
      return answer === "none"
    case "there":
      return answer === "yes"
    case "NotFound":
      return answer === "no"
    default:
      return answer === "problem"
  }
}
