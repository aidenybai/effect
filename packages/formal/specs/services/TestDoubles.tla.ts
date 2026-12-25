// @mutant testing/TestConsole.ts :: warnLines: lines("warn"), => warnLines: lines("error"),
// @mutant testing/TestTerminal.ts :: script = unread.concat(script) => script = script.concat(unread)
// @mutant testing/TestTerminal.ts :: if (Option.isSome(input.value.input)) line += input.value.input.value => if (Option.isSome(input.value.input)) line = input.value.input.value
// @mutant workers/Transferable.ts :: tranferables = [] => void 0
// @mutant process/ChildProcess.ts :: return makePipedCommand(applyPrefix(self.left, prefixSpec), self.right, self.options) => return makePipedCommand(self.left, applyPrefix(self.right, prefixSpec), self.options)
import type * as Cause from "effect/Cause"
import * as Console from "effect/Console"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as ChildProcess from "effect/process/ChildProcess"
import * as Queue from "effect/Queue"
import * as Scope from "effect/Scope"
import type * as Terminal from "effect/Terminal"
import * as TestConsole from "effect/testing/TestConsole"
import * as TestTerminal from "effect/testing/TestTerminal"
import * as Transferable from "effect/workers/Transferable"
import { check, World } from "../../src/World.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const print = {
  log: Console.log,
  error: Console.error,
  warn: Console.warn,
  info: Console.info,
  debug: Console.debug,
  trace: Console.trace
}
const linesOf = {
  log: TestConsole.logLines,
  error: TestConsole.errorLines,
  warn: TestConsole.warnLines,
  info: TestConsole.infoLines,
  debug: TestConsole.debugLines,
  trace: TestConsole.traceLines
}

type Method = "log" | "error" | "warn" | "info" | "debug" | "trace"

/** Each list has the arguments of its own method, in the order of the calls. */
export const recordsLines = (first: Method, second: Method, asked: Method) => {
  const world = new World()
  const methods = [first, second]
  const lines = world.sync(
    Effect.gen(function*() {
      for (const [index, method] of methods.entries()) yield* print[method](index, method)
      return yield* linesOf[asked]
    }).pipe(Effect.provide(TestConsole.layer))
  )
  check(
    lines.join() === methods.flatMap((method, index) => method === asked ? [index, method] : []).join(),
    lines.join()
  )
}

const keysOf = (inputs: ReadonlyArray<Terminal.UserInput>) => inputs.map(({ key }) => key.name).join("")

type Key = "a" | "b" | "\n"

/** What one reader leaves is there for the next, in the order it was typed. */
export const readersShare = (first: Key, second: Key, third: Key, taken: 0 | 1 | 2 | 3, isLate: boolean) => {
  const world = new World()
  const text = first + second + third
  const names = Array.from(text, (char) => char === "\n" ? "enter" : char)
  const [one, two] = world.sync(Effect.gen(function*() {
    const terminal = yield* TestTerminal.make({ open: true })
    if (!isLate) yield* terminal.inputText(text)
    const read = (count: number) =>
      Effect.scoped(Effect.flatMap(terminal.readInput, (queue) =>
        Effect.gen(function*() {
          if (isLate && count === taken) yield* terminal.inputText(text)
          return count === 0
            ? []
            : yield* Queue.takeN(queue as Queue.Queue<Terminal.UserInput, Cause.Done>, count)
        })))
    return [yield* read(taken), isLate && taken === 3 ? [] : yield* read(3 - taken)] as const
  }))
  check(keysOf([...one, ...two]) === names.join("") || isLate, `${keysOf(one)} ${keysOf(two)}`)
}

/** An escape ends the input of a reader. What it left goes before what came after the escape. */
export const readersQuit = (taken: 0 | 1 | 2) => {
  const world = new World()
  const rest = world.sync(Effect.gen(function*() {
    const terminal = yield* TestTerminal.make()
    yield* terminal.inputText("a")
    yield* terminal.inputKey("escape")
    yield* terminal.inputText("b")
    yield* Effect.scoped(Effect.flatMap(terminal.readInput, (queue) =>
      taken === 0
        ? Effect.succeed([])
        : Queue.takeN(queue as Queue.Queue<Terminal.UserInput, Cause.Done>, taken)))
    return yield* Effect.scoped(
      Effect.flatMap(terminal.readInput, (queue) => Queue.takeAll(queue as Queue.Queue<Terminal.UserInput, Cause.Done>))
    )
  }))
  check(keysOf(rest) === ["aescape", "escape", "b"][taken], keysOf(rest))
}

/** `readLine` gives the lines one after the other, then the partial one, then `QuitError`. */
export const readsLines = (first: Key, second: Key, third: Key) => {
  const world = new World()
  const text = first + second + third
  const lines = text.split("\n")
  const last = lines.pop()!
  const expected = [...lines, ...(last === "" ? [] : [last]), "quit"]
  const actual = world.sync(Effect.gen(function*() {
    const terminal = yield* TestTerminal.make()
    yield* terminal.inputText(text)
    const read: Array<string> = []
    while (read[read.length - 1] !== "quit") {
      read.push(yield* Effect.catchTag(terminal.readLine, "QuitError", () => Effect.succeed("quit")))
    }
    return read
  }))
  check(actual.join("|") === expected.join("|"), `${JSON.stringify(text)}: ${actual.join("|")}`)
}

/** Two readers at once: the oldest gets what is typed, and the other gets it after the first one is gone. */
export const oldestReads = (isFirstClosed: boolean) => {
  const world = new World()
  const [first, second] = world.sync(Effect.gen(function*() {
    const terminal = yield* TestTerminal.make({ open: true })
    const [scopeA, scopeB] = [yield* Scope.make(), yield* Scope.make()]
    const a = yield* Scope.provide(terminal.readInput, scopeA)
    const b = yield* Scope.provide(terminal.readInput, scopeB)
    if (isFirstClosed) yield* Scope.close(scopeA, Exit.void)
    yield* terminal.inputText("ab")
    const read = (queue: typeof a) =>
      isFirstClosed === (queue === a) ? Effect.succeed([]) : Queue.takeAll(queue as Queue.Queue<Terminal.UserInput>)
    return [yield* read(a), yield* read(b)] as const
  }))
  check(keysOf(isFirstClosed ? second : first) === "ab", `${keysOf(first)} ${keysOf(second)}`)
}

/** Everything that was added is read once by `clear`. */
export const collects = (first: 0 | 1 | 2, second: 0 | 1 | 2, isCleared: boolean) => {
  const world = new World()
  const port = (name: string) => ({ name }) as unknown as globalThis.Transferable
  const given = [Array.from({ length: first }, () => port("a")), Array.from({ length: second }, () => port("b"))]
  const seen = world.sync(Effect.gen(function*() {
    const collector = yield* Transferable.makeCollector
    const add = (ports: ReadonlyArray<globalThis.Transferable>) =>
      Effect.provideService(Transferable.addAll(ports), Transferable.Collector, collector)
    yield* add(given[0])
    const cleared = isCleared ? yield* collector.clear : []
    yield* add(given[1])
    return [...cleared, ...(yield* collector.clear), ...(yield* collector.read)]
  }))
  const all = given.flat()
  check(seen.length === all.length && seen.every((item, index) => item === all[index]), `${seen.length}`)
}

type Step = "none" | "prefix" | "cwd" | "env"

const flatten = (command: ChildProcess.Command): ReadonlyArray<ChildProcess.StandardCommand> =>
  command._tag === "StandardCommand" ? [command] : [...flatten(command.left), ...flatten(command.right)]

/** A prefix goes before the first command of a pipe. A folder and an environment go to all of them, the last wins. */
export const buildsCommands = (first: Step, second: Step, third: Step, isLeftNested: boolean) => {
  const [a, b, c] = ["a", "b", "c"].map((name) => ChildProcess.make(name, ["x"], { env: { own: name } }))
  let command: ChildProcess.Command = isLeftNested
    ? ChildProcess.pipeTo(ChildProcess.pipeTo(a, b), c)
    : ChildProcess.pipeTo(a, ChildProcess.pipeTo(b, c))
  const steps = [first, second, third]
  for (const [index, step] of steps.entries()) {
    if (step === "prefix") command = ChildProcess.prefix(command, `p${index}`, ["y"])
    if (step === "cwd") command = ChildProcess.setCwd(command, `/${index}`)
    if (step === "env") command = ChildProcess.setEnv(command, { last: String(index), [`k${index}`]: "1" })
  }
  const commands = flatten(command)
  const words = commands.map((part) => [part.command, ...part.args].join(" ")).join(" | ")
  const prefix = steps.map((step, index) => step === "prefix" ? `p${index} y ` : "").reverse().join("")
  check(words === `${prefix}a x | b x | c x`, words)
  const cwd = steps.lastIndexOf("cwd")
  check(commands.every((part) => part.options.cwd === (cwd === -1 ? undefined : `/${cwd}`)), "folder")
  const env = steps.lastIndexOf("env")
  check(
    commands.every((part, index) =>
      part.options.env?.own === "abc"[index] && part.options.env.last === (env === -1 ? undefined : String(env)) &&
      steps.every((step, at) => (part.options.env?.[`k${at}`] === "1") === (step === "env"))
    ),
    "environment"
  )
}

/** The names of extra files of a process and their numbers are inverse. Below 3 are the standard ones. */
export const namesFiles = (fd: 0 | 1 | 2 | 3 | 4 | 10 | 123) => {
  check(ChildProcess.parseFdName(ChildProcess.fdName(fd)) === (fd < 3 ? undefined : fd), String(fd))
  check(ChildProcess.parseFdName(`x${ChildProcess.fdName(fd)}`) === undefined, "nothing before the name")
}
