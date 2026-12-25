// @effect-diagnostics apiStabilityLeak:off
import * as CliOutput from "effect/cli/CliOutput"
import * as TerminalCapabilities from "effect/cli/TerminalCapabilities"
import * as Effect from "effect/Effect"
import * as FileSystem from "effect/FileSystem"
import * as Layer from "effect/Layer"
import * as Path from "effect/Path"
import * as ChildProcessSpawner from "effect/process/ChildProcessSpawner"
import * as Stdio from "effect/Stdio"
import * as TestConsole from "effect/testing/TestConsole"
import * as TestTerminal from "effect/testing/TestTerminal"

/** What a command needs, with files that don't exist and no processes. The help has its own checks, in CliText. */
export const environment = Layer.mergeAll(
  TestConsole.layer,
  CliOutput.layerPresenter({ present: () => Effect.void }),
  FileSystem.layerNoop({}),
  Path.layer,
  TestTerminal.layer(),
  Stdio.layerTest({}),
  Layer.succeed(TerminalCapabilities.TerminalCapabilities, { canColor: false, canAnimate: false, canPrompt: false }),
  Layer.succeed(
    ChildProcessSpawner.ChildProcessSpawner,
    ChildProcessSpawner.make(() => Effect.die("no processes"))
  )
)
