// @heap 10000
// @mutant schema/SchemaAOTCompiler/Build.ts :: if (exports.length === 0) continue => if (exports.length < 0) continue
// @mutant schema/SchemaAOTCompiler/Build.ts :: return normalized.startsWith(".") ? normalized : `./${normalized}` => return normalized
// @mutant schema/SchemaAOTCompiler/Build.ts :: if (typeof loaded !== "object" || loaded === null) { => if (typeof loaded !== "object") {
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that read URLs.
import "./url.ts"
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as FileSystem from "effect/FileSystem"
import * as Option from "effect/Option"
import * as Path from "effect/Path"
import * as Schema from "effect/Schema"
import * as Build from "effect/schema/SchemaAOTCompiler/Build"
import { runtime } from "effect/schema/SchemaCompiler/runtime"
import * as SchemaAST from "effect/SchemaAST"
import { check, World } from "../../src/World.ts"

// Each call makes new nodes, so installing one build doesn't compile the schemas of the next.
const makeModules = () => {
  const User = Schema.Struct({ id: Schema.FiniteFromString, name: Schema.String.check(Schema.isMinLength(2)) })
  return {
    user: { User, Alias: User, make: () => 1 },
    plain: { Name: Schema.String.check(Schema.isMinLength(2)), version: 1 },
    none: { version: 1 }
  }
}

interface Written {
  path: string
  source: string
}

const run = (
  modules: Record<string, Build.ModuleLoader>,
  outFile: string,
  operations: ReadonlyArray<Build.Operation> | undefined,
  written: Array<Written>
): Exit.Exit<Build.BuildResult, unknown> => {
  const world = new World()
  const fs = FileSystem.makeNoop({
    makeDirectory: () => Effect.void,
    writeFileString: (path, source) =>
      Effect.sync(() => {
        written.push({ path, source })
      })
  })
  const fiber = world.fork(
    Build.build({ modules, baseUrl: "file:///app/src/", outFile, operations }).pipe(
      Effect.provideService(FileSystem.FileSystem, fs),
      Effect.provide(Path.layer)
    )
  )
  while (fiber.pollUnsafe() === undefined && world.runBatch()) {}
  return fiber.pollUnsafe()!
}

/** Resolves at once, as a promise would later. */
const load = (value: unknown): Build.ModuleLoader => () => ({
  // oxlint-disable-next-line unicorn/no-thenable -- A promise that settles at once
  then: (onValue: any) => onValue(value)
} as PromiseLike<unknown>)

/** Loads the written module as a runtime does, with its imports resolved from the folder of the file. */
const install = ({ path, source }: Written, modules: Record<string, unknown>) => {
  const names: Array<string> = []
  const values: Array<unknown> = []
  const lines = source.split("\n").filter((line) => {
    const found = /^import (?:\* as (\w+)|\{ ?runtime(?: as (\w+))? ?\}) from "([^"]+)";?$/.exec(line)
    if (found === null) return true
    names.push(found[1] ?? found[2] ?? "runtime")
    if (found[3] === "effect/SchemaAST") values.push(SchemaAST)
    else if (found[3].startsWith("effect/")) values.push(runtime)
    else {
      check(found[3].startsWith("."), `${found[3]} isn't a relative import`)
      const url = new URL(found[3], `file://${path}`).pathname
      check(url in modules, `${url} isn't a module`)
      values.push(modules[url])
    }
    return false
  })
  const body = lines.map((line) => line.trim()).join("\n").replace("export function install", "function install")
  globalThis.Function(...names, body)(...values)
}

const decode = (schema: any, value: unknown): unknown => {
  const exit = Schema.decodeUnknownExit(schema as Schema.Codec<any>)(value)
  return Exit.isSuccess(exit) ? exit.value : "invalid"
}

/** Builds change caches of Effect: tla-ts has to see that the laws change something. */
let builds = 0

/** The written module installs every exported schema once, and compiled schemas give what others give. */
export const buildsInstallEachSchema = (
  modules: "user" | "both" | "none",
  operation: "default" | "all"
) => {
  builds++
  // The folder has nothing to do with the operation, so not every pair of them runs.
  const isDeep = operation === "all"
  const outFile = isDeep ? "/app/gen/deep/out.mjs" : "/app/src/out.mjs"
  const real = makeModules()
  const all = { "./user.ts": load(real.user), "./lib/plain.ts": load(real.plain), "./none.ts": load(real.none) }
  const chosen: Record<string, Build.ModuleLoader> = modules === "user"
    ? { "./user.ts": all["./user.ts"] }
    : modules === "both"
    ? { "./none.ts": all["./none.ts"], "./lib/plain.ts": all["./lib/plain.ts"], "./user.ts": all["./user.ts"] }
    : { "./none.ts": all["./none.ts"] }
  const operations: ReadonlyArray<Build.Operation> | undefined = operation === "default"
    ? undefined
    : ["make", "is", "encode", "decode", "is"]
  const written: Array<Written> = []
  const exit = run(chosen, outFile, operations, written)
  check(Exit.isSuccess(exit), "the build fails")
  if (Exit.isFailure(exit)) return
  const [count, schemas] = modules === "user" ? [1, 2] : modules === "none" ? [0, 0] : [2, 3]
  check(exit.value.modules === count && exit.value.schemas === schemas, `counts ${JSON.stringify(exit.value)}`)
  check(exit.value.outFile === outFile && written.length === 1 && written[0].path === outFile, "writes another file")
  // The order of the modules doesn't change the text.
  if (modules === "both") {
    const again: Array<Written> = []
    run(all, outFile, operations, again)
    check(again[0].source === written[0].source, "the text depends on the order of the modules")
  }
  install(written[0], {
    "/app/src/user.ts": real.user,
    "/app/src/lib/plain.ts": real.plain,
    "/app/src/none.ts": real.none
  })
  const { User } = real.user
  check(JSON.stringify(decode(User, { id: "1", name: "ab" })) === "{\"id\":1,\"name\":\"ab\"}", "decodes another value")
  check(decode(User, { id: "1", name: "a" }) === "invalid", "decodes an invalid value")
  check(
    JSON.stringify(Schema.encodeUnknownSync(User)({ id: 1, name: "ab" })) === "{\"id\":\"1\",\"name\":\"ab\"}",
    "encodes"
  )
  check(Schema.is(User)({ id: 1, name: "ab" }) && !Schema.is(User)({ id: "1", name: "ab" }), "guards another type")
}

type Problem = "rejects" | "throws" | "notANamespace" | "nothing" | "notAFile" | "badUrl"

/** Each problem is a typed error that names the module, and no file is written. */
export const problemsAreNamed = (problem: Problem) => {
  builds++
  const { user } = makeModules()
  const specifier = problem === "notAFile" ? "https://host/a.ts" : problem === "badUrl" ? "http://[" : "./a.ts"
  const loaders: Record<Problem, Build.ModuleLoader> = {
    // oxlint-disable-next-line unicorn/no-thenable -- A promise that settles at once
    rejects: () => ({ then: (_: unknown, onError: any) => onError("no") }) as PromiseLike<unknown>,
    throws: () => {
      throw new Error("no")
    },
    notANamespace: load(1),
    nothing: load(null),
    notAFile: load(user),
    badUrl: load(user)
  }
  const kinds: Record<Problem, Build.BuildError["kind"]> = {
    rejects: "LoadModule",
    throws: "LoadModule",
    notANamespace: "InvalidModule",
    nothing: "InvalidModule",
    notAFile: "ResolveModule",
    badUrl: "ResolveModule"
  }
  const written: Array<Written> = []
  const exit = run({ [specifier]: loaders[problem] }, "/app/out.mjs", undefined, written)
  check(Exit.isFailure(exit) && written.length === 0, "the build goes on")
  if (Exit.isSuccess(exit)) return
  const error: any = Option.getOrUndefined(Cause.findErrorOption(exit.cause))
  check(error?._tag === "BuildError" && error.kind === kinds[problem], `fails with ${error?.kind}`)
  check(error.module === specifier, `names ${error.module}`)
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
