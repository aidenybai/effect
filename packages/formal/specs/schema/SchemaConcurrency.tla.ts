// @heap 10000
// @mutant SchemaAST.ts :: : parsePropertiesConcurrent(state, properties!, { concurrency }) => : parsePropertiesConcurrent(state, properties!, { concurrency: 3 })
// @mutant SchemaAST.ts :: : parseArrayConcurrent(state, input, { concurrency, end }) => : parseArray(state, input, { end })
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Option from "effect/Option"
import * as Schema from "effect/Schema"
import * as SchemaIssue from "effect/SchemaIssue"
import * as SchemaParser from "effect/SchemaParser"
import * as SchemaTransformation from "effect/SchemaTransformation"
import { World } from "../../src/World.ts"

type State = "waiting" | "running" | "valid" | "invalid" | "stopped"

const world = new World()
const states: Array<State> = ["waiting", "waiting", "waiting"]
const resumes: Array<((isValid: boolean) => void) | undefined> = [undefined, undefined, undefined]
let limit = 0
let mode: "first" | "all" = "first"
let shape: "struct" | "tuple" | "record" = "struct"
let fiber: Fiber.Fiber<any, SchemaIssue.Issue> | undefined

/** Decodes the text of its position when the check answers. */
const Child = Schema.String.pipe(Schema.decodeTo(
  Schema.String,
  SchemaTransformation.transformEffect({
    decode: (text: string) =>
      Effect.callback<string, SchemaIssue.Issue>((resume) => {
        const index = Number(text)
        states[index] = "running"
        resumes[index] = (isValid) => {
          states[index] = isValid ? "valid" : "invalid"
          resume(isValid ? Effect.succeed(`${text}!`) : Effect.fail(new SchemaIssue.InvalidValue()))
        }
        return Effect.sync(() => {
          states[index] = "stopped"
          resumes[index] = undefined
        })
      }),
    encode: (text: string) => Effect.succeed(text)
  })
))

const schemas = {
  struct: Schema.Struct({ k0: Child, k1: Child, k2: Child }),
  tuple: Schema.Tuple([Child, Child, Child]),
  record: Schema.Record(Schema.String, Child)
}

/** @fair */
export const start = (nextShape: "struct" | "tuple" | "record", nextMode: "first" | "all", nextLimit: 1 | 2) => {
  if (fiber !== undefined) return
  shape = nextShape
  mode = nextMode
  limit = nextLimit
  const input = shape === "tuple" ? ["0", "1", "2"] : { k0: "0", k1: "1", k2: "2" }
  const decode: (input: unknown, options: object) => Effect.Effect<any, SchemaIssue.Issue> = SchemaParser
    .decodeUnknownEffect(schemas[shape] as Schema.Codec<any, any>)
  fiber = world.fork(decode(input, { errors: mode, concurrency: limit }))
}

/** @fair */
export const answer = (index: 0 | 1 | 2, isValid: boolean) => {
  const resume = resumes[index]
  resumes[index] = undefined
  if (resume !== undefined) resume(isValid)
}

/** @fair */
export const runTask = (index: 0 | 1) => {
  world.runTask(index)
}

const count = (state: State) => states.filter((other) => other === state).length

export const keepsTheLimit = () => count("running") <= limit

/** Children start in the order of their positions. */
export const startsInOrder = () =>
  states.every((state, index) => state !== "waiting" || states[index + 1] !== "running")

/** The output has each child at its place, in whatever order they finish. */
export const outcomeIsRight = () => {
  const exit = fiber?.pollUnsafe()
  if (exit === undefined) return true
  if (count("running") > 0) return false
  if (Exit.isSuccess(exit)) {
    const values = shape === "tuple" ? exit.value : [exit.value.k0, exit.value.k1, exit.value.k2]
    return count("valid") === 3 && values.join() === "0!,1!,2!"
  }
  const issue = Option.getOrThrow(Cause.findErrorOption(exit.cause))
  const text = SchemaIssue.defaultFormatter(issue)
  const isNamed = states.map((_, index) => text.includes(shape === "tuple" ? `[${index}]` : `["k${index}"]`))
  if (mode === "all") {
    return count("valid") + count("invalid") === 3 && count("invalid") > 0 &&
      states.every((state, index) => isNamed[index] === (state === "invalid"))
  }
  return count("invalid") > 0 && isNamed.filter(Boolean).length === 1 && states[isNamed.indexOf(true)] === "invalid"
}

/** @eventually */
export const ends = () => fiber?.pollUnsafe() !== undefined
