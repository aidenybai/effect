/**
 * Runs the specs: `node src/run.ts [prove] [model] [code] [mutants] [reference] [filter...]`.
 *
 * - `prove` checks every `*Proofs.tla` with `tla tlapm`.
 * - `model` checks every `Spec.cfg` and `Spec.<variant>.cfg` with `tla`.
 * - `code` checks every `*.tla.ts`, which runs the real source of `effect`.
 * - `mutants` breaks the real source as the `@mutant` lines of a `*.tla.ts` say,
 *   and fails for each one that the check doesn't notice.
 * - `reference` compares the results of `prove` and `model` with the OCaml
 *   tlapm and the Java TLC. It needs `tlapm` on the PATH and `TLA2TOOLS_JAR`.
 *
 * Without a mode it runs the first three. A filter is a part of a path, and
 * `--part=2/3` runs the second third of what is left. The results go to `.results`, where `src/coverage.ts` reads them.
 */
import { spawn } from "node:child_process"
import * as fs from "node:fs"
import * as os from "node:os"
import * as path from "node:path"

const modes = ["prove", "model", "code", "mutants", "reference"] as const
type Mode = (typeof modes)[number]

export interface Result {
  readonly mode: Mode
  readonly file: string
  readonly name: string
  readonly ok: boolean
  readonly seconds: number
  readonly states?: number | undefined
  readonly generated?: number | undefined
  readonly laws?: number | undefined
  readonly proved?: number | undefined
  readonly failed?: number | undefined
  readonly detail?: string | undefined
  /** Why a mutant counts as caught. */
  readonly killedBy?: string | undefined
}

interface Output {
  readonly code: number | null
  readonly text: string
  readonly seconds: number
}

interface Job {
  readonly mode: Mode
  readonly file: string
  readonly name: string
  readonly run: () => Promise<Partial<Result> & { readonly ok: boolean }>
}

const root = path.join(import.meta.dirname, "..")
const tla = path.join(root, "node_modules/tla/dist/cli.js")
const resultsDirectory = path.join(root, ".results")

const args = process.argv.slice(2)
const isMode = (arg: string): arg is Mode => (modes as ReadonlyArray<string>).includes(arg)
const selected = args.filter(isMode)
const active: ReadonlyArray<Mode> = selected.length > 0 ? selected : ["prove", "model", "code"]
/** Proves again instead of reading the results of earlier runs. */
const isCold = args.includes("--cold")
const filters = args.filter((arg) => !isMode(arg) && !arg.startsWith("--"))
/** `--part=2/3`: which part of the jobs to run, and how many parts there are. */
const [part, partCount] = (args.find((arg) => arg.startsWith("--part="))?.slice("--part=".length) ?? "1/1")
  .split("/").map(Number)
if (!(Number.isInteger(part) && Number.isInteger(partCount) && part >= 1 && part <= partCount)) {
  throw new Error("--part needs a number and a count, such as --part=2/3")
}
const jobCount = Number(process.env.FORMAL_JOBS ?? Math.max(1, Math.floor(os.availableParallelism() / 2)))

const execute = (
  command: string,
  commandArgs: ReadonlyArray<string>,
  cwd: string,
  env: Record<string, string> = {},
  timeoutSeconds: number = 900
): Promise<Output> =>
  new Promise((resolve) => {
    const start = performance.now()
    const child = spawn(command, commandArgs, { cwd, env: { ...process.env, ...env }, timeout: timeoutSeconds * 1000 })
    let text = ""
    child.stdout.on("data", (chunk) => text += chunk)
    child.stderr.on("data", (chunk) => text += chunk)
    child.on("error", (error) => text += String(error))
    child.on("close", (code) => resolve({ code, text, seconds: (performance.now() - start) / 1000 }))
  })

const files = fs.globSync("specs/**/*", { cwd: root }).sort()

const readDirectives = (file: string, name: string): Array<string> =>
  fs.readFileSync(path.join(root, file), "utf8").split("\n").flatMap((line) => {
    const prefix = `// @${name} `
    return line.startsWith(prefix) ? [line.slice(prefix.length).trim()] : []
  })

const countStates = (text: string) => {
  const counts = [...text.matchAll(/([\d,]+) states generated, ([\d,]+) distinct states found/g)].at(-1)
  const parse = (value: string | undefined) => value === undefined ? undefined : Number(value.replaceAll(",", ""))
  return { generated: parse(counts?.[1]), states: parse(counts?.[2]) }
}

/** The last lines, after the errors above them: a long trace would hide which property is violated. */
const getError = (text: string): string => {
  const lines = text.split("\n").filter((line) => !/^(Parsing|Semantic|Linting|Progress)/.test(line))
  return [
    // The message of an `Assert` is on the line after the error.
    ...lines.slice(0, -60).filter((line, index, all) => line.startsWith("Error:") || all[index - 1]?.endsWith("was:")),
    ...lines.slice(-60)
  ].join("\n")
}

const scratch = () => fs.mkdtempSync(path.join(os.tmpdir(), "formal-"))

const checkModel = async (file: string, command: "tla" | "java"): Promise<Partial<Result> & { ok: boolean }> => {
  const directory = path.join(root, path.dirname(file))
  const config = path.basename(file)
  const module = `${config.split(".")[0]}.tla`
  const metadata = scratch()
  const output = command === "tla"
    ? await execute("node", [tla, module, "-config", config, "-noTE", "-metadir", metadata], directory)
    : await execute("java", [
      "-XX:+UseParallelGC",
      "-cp",
      process.env.TLA2TOOLS_JAR ?? "tla2tools.jar",
      "tlc2.TLC",
      module,
      "-config",
      config,
      "-metadir",
      metadata
    ], directory)
  fs.rmSync(metadata, { recursive: true, force: true })
  const isOk = output.code === 0 && output.text.includes("No error has been found")
  return {
    ok: isOk,
    seconds: output.seconds,
    ...countStates(output.text),
    detail: isOk ? undefined : getError(output.text)
  }
}

const proveModule = async (file: string, command: "tla" | "tlapm"): Promise<Partial<Result> & { ok: boolean }> => {
  const directory = path.join(root, path.dirname(file))
  const module = path.basename(file)
  const cache = command === "tla" ? path.join(root, ".tlacache") : scratch()
  const prefix = command === "tla" ? [tla, "tlapm"] : []
  const output = await execute(
    command === "tla" ? "node" : "tlapm",
    [
      ...prefix,
      "--strict",
      // Three times the usual time limits, because a slow machine misses them on a few steps.
      "--stretch",
      "3",
      ...(isCold || command === "tlapm" ? ["--nofp"] : []),
      "--cache-dir",
      cache,
      module
    ].filter((arg) => command === "tla" || arg !== "--strict"),
    directory
  )
  if (command === "tlapm") fs.rmSync(cache, { recursive: true, force: true })
  const proved = output.text.match(/All (\d+) obligations? proved/)
  const failed = output.text.match(/(\d+)\/(\d+) obligations? failed/)
  const isOk = output.code === 0 && proved !== null
  return {
    ok: isOk,
    seconds: output.seconds,
    proved: proved !== null ? Number(proved[1]) : failed !== null ? Number(failed[2]) - Number(failed[1]) : 0,
    failed: failed !== null ? Number(failed[1]) : 0,
    detail: isOk ? undefined : getError(output.text)
  }
}

const checkCode = async (file: string, base: string = root): Promise<Partial<Result> & { ok: boolean }> => {
  const heap = readDirectives(file, "heap")[0] ?? "4000"
  const flags = readDirectives(file, "flags").flatMap((line) => line.split(/\s+/))
  const metadata = scratch()
  const output = await execute(
    "node",
    [tla, path.basename(file), "-noTE", "-strictThrows", "-metadir", metadata, ...flags],
    path.join(base, path.dirname(file)),
    { NODE_OPTIONS: `--max-old-space-size=${heap}` },
    Number(readDirectives(file, "timeout")[0] ?? 900)
  )
  fs.rmSync(metadata, { recursive: true, force: true })
  // tla-ts exits with 0 when it can't call an export, which would hide an unchecked law.
  const skipped = output.text.split("\n").filter((line) => /tla-ts calls no |tla-ts checks \d+ of the/.test(line))
  const isOk = output.code === 0 && output.text.includes("No error has been found") && skipped.length === 0
  return {
    ok: isOk,
    seconds: output.seconds,
    ...countStates(output.text),
    laws: fs.readFileSync(path.join(root, file), "utf8").match(/^export (const|function) /gm)?.length ?? 0,
    detail: isOk ? undefined : [...skipped, getError(output.text)].join("\n")
  }
}

const copySource = (target: string) => {
  const effect = path.join(root, "../effect")
  const copy = path.join(target, "node_modules/effect")
  fs.cpSync(path.join(effect, "src"), path.join(copy, "src"), { recursive: true })
  fs.copyFileSync(path.join(effect, "package.json"), path.join(copy, "package.json"))
  if (fs.existsSync(path.join(effect, "node_modules"))) {
    fs.symlinkSync(path.join(effect, "node_modules"), path.join(copy, "node_modules"))
  }
  fs.writeFileSync(
    path.join(target, "tsconfig.json"),
    JSON.stringify({ extends: path.join(root, "../../tsconfig.base.json") })
  )
  for (const name of ["src", "specs", "package.json"]) {
    fs.cpSync(path.join(root, name), path.join(target, name), { recursive: true })
  }
}

/** A mutant is `<file in effect/src> :: <text> => <replacement>`. The text must occur once. */
const checkMutant = async (file: string, mutant: string): Promise<Partial<Result> & { ok: boolean }> => {
  const parts = mutant.match(/^(\S+) :: (.+?) => (.*)$/)
  if (parts === null) return { ok: false, detail: `Can't read the mutant ${mutant}` }
  const directory = scratch()
  const target = path.join(directory, "formal")
  copySource(target)
  // A spec reaches an internal module by the path that TypeScript resolves too, `../../../effect/src/...`.
  fs.symlinkSync(path.join(target, "node_modules/effect"), path.join(directory, "effect"))
  const source = path.join(target, "node_modules/effect/src", parts[1])
  const text = fs.readFileSync(source, "utf8")
  if (text.split(parts[2]).length !== 2) {
    fs.rmSync(directory, { recursive: true, force: true })
    return { ok: false, detail: `${parts[1]} has ${text.split(parts[2]).length - 1} places with ${parts[2]}` }
  }
  fs.writeFileSync(source, text.replace(parts[2], () => parts[3]))
  const result = await checkCode(file, target)
  fs.rmSync(directory, { recursive: true, force: true })
  // Only a violated property counts. A mutant that doesn't compile proves nothing.
  // Neither does one that uses something that tla-ts can't check.
  const lines = (result.detail ?? "").split("\n")
  const reason = lines.findIndex((line) =>
    /(is|was|were) violated|Assert evaluated to FALSE|Deadlock reached/.test(line)
  )
  const isKilled = !result.ok && reason !== -1 && !/"tla-ts can't /.test(result.detail ?? "")
  return {
    ...result,
    ok: isKilled,
    killedBy: isKilled ? lines.slice(reason, reason + 2).join(" ").slice(0, 400) : undefined,
    detail: isKilled ? undefined : `The check didn't notice this mutant.\n${result.detail ?? ""}`
  }
}

const compare = async (
  ours: Promise<Partial<Result> & { ok: boolean }>,
  theirs: Promise<Partial<Result> & { ok: boolean }>
): Promise<Partial<Result> & { ok: boolean }> => {
  const [mine, reference] = [await ours, await theirs]
  const isSame = mine.ok && reference.ok && mine.states === reference.states &&
    mine.generated === reference.generated &&
    mine.proved === reference.proved
  return {
    ...reference,
    ok: isSame,
    detail: isSame ? undefined : `tla-ts: ${JSON.stringify(mine)}\nreference: ${JSON.stringify(reference)}`
  }
}

const allJobs: Array<Job> = files.flatMap((file): Array<Job> => {
  const name = path.basename(file)
  if (name.endsWith("Proofs.tla")) {
    return [
      { mode: "prove", file, name, run: () => proveModule(file, "tla") },
      { mode: "reference", file, name, run: () => compare(proveModule(file, "tla"), proveModule(file, "tlapm")) }
    ]
  }
  if (name.endsWith(".cfg")) {
    return [
      { mode: "model", file, name, run: () => checkModel(file, "tla") },
      { mode: "reference", file, name, run: () => compare(checkModel(file, "tla"), checkModel(file, "java")) }
    ]
  }
  if (name.endsWith(".tla.ts")) {
    return [
      { mode: "code", file, name, run: () => checkCode(file) },
      ...readDirectives(file, "mutant").map((mutant): Job => ({
        mode: "mutants",
        file,
        name: `${name} ${mutant}`,
        run: () => checkMutant(file, mutant)
      }))
    ]
  }
  return []
})
const jobs = allJobs
  .filter((job) =>
    active.includes(job.mode) && (filters.length === 0 || filters.some((filter) => job.file.includes(filter)))
  )
  .filter((_, index) => index % partCount === part - 1)

const results: Array<Result> = []
const queue = [...jobs]
const getKey = (item: Job | Result) => `${item.mode} ${item.file} ${item.name}`
const start = performance.now()
const work = async () => {
  for (let job = queue.shift(); job !== undefined; job = queue.shift()) {
    const result: Result = { mode: job.mode, file: job.file, name: job.name, seconds: 0, ...await job.run() }
    results.push(result)
    const count = result.proved !== undefined ? `${result.proved} proved` : `${result.states ?? "?"} states`
    console.log(
      `${result.ok ? "ok  " : "FAIL"} ${job.mode} ${job.file}${
        job.mode === "mutants" ? ` [${job.name}]` : ""
      } ${count} ${result.seconds.toFixed(1)}s`
    )
    if (!result.ok) console.log(result.detail)
  }
}
await Promise.all(Array.from({ length: jobCount }, work))

fs.mkdirSync(resultsDirectory, { recursive: true })
for (const mode of active) {
  const file = path.join(resultsDirectory, `${mode}.json`)
  const previous: Array<Result> = fs.existsSync(file) ? JSON.parse(fs.readFileSync(file, "utf8")) : []
  const merged = new Map([...previous, ...results].map((result) => [getKey(result), result]))
  const known = allJobs.flatMap((job) => job.mode === mode ? merged.get(getKey(job)) ?? [] : [])
  fs.writeFileSync(file, JSON.stringify(known, null, 2) + "\n")
}

const failures = results.filter((result) => !result.ok)
const sum = (select: (result: Result) => number | undefined) =>
  results.reduce((total, result) => total + (select(result) ?? 0), 0)
console.log(
  `\n${results.length - failures.length}/${results.length} passed, ${
    sum((result) => result.proved)
  } obligations proved, ` +
    `${sum((result) => result.states)} distinct states, ${((performance.now() - start) / 1000).toFixed(0)}s`
)
process.exitCode = failures.length === 0 && results.length > 0 ? 0 : 1
