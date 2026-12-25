// @heap 4000
// @timeout 600
// @mutant reactivity/AtomRpc.ts :: atom = self.runtime.factory.withReactivity(reactivityKeys)(atom) => atom.keepAlive
// @mutant reactivity/AtomRpc.ts :: return yield* (reactivityKeys ? Reactivity.mutation(effect, reactivityKeys) : effect) => return yield* effect
// @mutant reactivity/AtomHttpApi.ts :: Schema.isSchemaError(e) || HttpClientError.isHttpClientError(e) ? Effect.die(e) : Effect.fail(e) => Effect.fail(e)
// @mutant reactivity/AtomHttpApi.ts :: headers: request.headers, => headers: undefined,
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebBuffers.ts"
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as HttpApi from "effect/http-api/HttpApi"
import * as HttpApiEndpoint from "effect/http-api/HttpApiEndpoint"
import * as HttpApiGroup from "effect/http-api/HttpApiGroup"
import * as HttpClient from "effect/http/HttpClient"
import * as HttpClientError from "effect/http/HttpClientError"
import type * as HttpClientRequest from "effect/http/HttpClientRequest"
import type { HttpClientResponse } from "effect/http/HttpClientResponse"
import * as Layer from "effect/Layer"
import type * as AsyncResult from "effect/reactivity/AsyncResult"
import type * as Atom from "effect/reactivity/Atom"
import * as AtomHttpApi from "effect/reactivity/AtomHttpApi"
import * as AtomRegistry from "effect/reactivity/AtomRegistry"
import * as AtomRpc from "effect/reactivity/AtomRpc"
import * as Rpc from "effect/rpc/Rpc"
import * as RpcGroup from "effect/rpc/RpcGroup"
import * as Schema from "effect/Schema"
import { check, getProblem } from "./Problems.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5
Date.now = () => 0

/** The laws share no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => getProblem()

export const isRight = () => getProblem() === ""

/** The answer of the server, and what it was asked. */
let answer: "right" | "declared" | "undeclared" = "right"
let asked: ReadonlyArray<string> = []

const group = RpcGroup.make(
  Rpc.make("get", { payload: { id: Schema.String }, success: Schema.Number, error: Schema.String }),
  Rpc.make("set", { payload: { id: Schema.String }, success: Schema.Number, error: Schema.String })
)

class RpcClient extends AtomRpc.Service<RpcClient>()("RpcClient", {
  group,
  protocol: Layer.empty as Layer.Layer<any>,
  makeEffect: Effect.succeed(
    ((tag: string, payload: { readonly id: string }) =>
      Effect.suspend(() => {
        asked = [...asked, `${tag} ${payload.id}`]
        return answer === "right" ? Effect.succeed(asked.length) : Effect.fail("no")
      })) as never
  )
}) {}

const api = HttpApi.make("api").add(
  HttpApiGroup.make("group").add(
    HttpApiEndpoint.get("get", "/:id", {
      params: { id: Schema.String },
      headers: { "x-a": Schema.optionalKey(Schema.String) },
      success: Schema.Number,
      error: Schema.String
    })
  )
)

class ApiClient extends AtomHttpApi.Service<ApiClient>()("ApiClient", {
  api,
  baseUrl: "http://a.test",
  httpClient: Layer.succeed(
    HttpClient.HttpClient,
    // `HttpClient.make` would start a span, with a clock that tla-ts doesn't have.
    HttpClient.makeWith(
      Effect.flatMap((request: HttpClientRequest.HttpClientRequest) => {
        asked = [...asked, request.url]
        return answer === "undeclared"
          ? Effect.fail(
            new HttpClientError.HttpClientError({ reason: new HttpClientError.TransportError({ request }) })
          )
          : Effect.succeed({
            request,
            status: answer === "right" ? 200 : 500,
            headers: { "content-type": "application/json" },
            text: Effect.succeed(answer === "right" ? "1" : `"no"`),
            json: Effect.succeed(answer === "right" ? 1 : "no"),
            arrayBuffer: Effect.succeed(new TextEncoder().encode(answer === "right" ? "1" : `"no"`).buffer)
          } as unknown as HttpClientResponse)
      }),
      Effect.succeed as HttpClient.HttpClient.Preprocess<never, never>
    )
  )
}) {}

/** Runs what the registry schedules at once. */
const makeRegistry = () => {
  const tasks: Array<() => void> = []
  const registry = AtomRegistry.make({
    scheduleTask: (task) => {
      tasks.push(task)
      return () => {}
    }
  })
  return {
    registry,
    settle: () => {
      for (let task = tasks.shift(); task !== undefined; task = tasks.shift()) task()
    }
  }
}

type Id = "a" | "b"
type Keys = "user" | "user:1" | "other" | undefined

/** Equal calls are one atom, so they share its result, and any other call is another atom. */
export const sharesCalls = (
  id: Id,
  header: Id | undefined,
  key: Keys,
  staleTime: 0 | 5 | undefined,
  isHttp: boolean
) => {
  const make = (id: Id, header: Id | undefined, key: Keys, staleTime: 0 | 5 | undefined): object => {
    const headers = header === undefined ? {} : { "x-a": header }
    const options = { reactivityKeys: key === undefined ? undefined : [key], staleTime }
    return isHttp
      ? ApiClient.query("group", "get", { params: { id }, headers, ...options })
      : RpcClient.query("get", { id }, { headers, ...options })
  }
  const isFirst = id === "a" && header === "a" && key === "user" && staleTime === 5
  check((make(id, header, key, staleTime) === make("a", "a", "user", 5)) === isFirst, `${id} ${header} ${key}`)
  check(make(id, header, key, staleTime) === make(id, header, key, staleTime), "the same call twice")
}

/** A mutation runs the queries again that have one of its keys, and only if it succeeds. */
export const refetches = (query: Keys, mutation: Keys, isFailing: boolean) => {
  asked = []
  answer = "right"
  const { registry, settle } = makeRegistry()
  const atom = RpcClient.query("get", { id: "a" }, { reactivityKeys: query === undefined ? undefined : [query] })
  registry.mount(atom)
  settle()
  check(asked.join() === "get a", `asks for ${asked}`)
  const set = RpcClient.mutation("set")
  registry.mount(set)
  if (isFailing) answer = "declared"
  registry.set(set, { payload: { id: "a" }, reactivityKeys: mutation === undefined ? undefined : [mutation] })
  settle()
  const isRelated = query !== undefined && query === mutation && !isFailing
  check(asked.join() === `get a,set a${isRelated ? ",get a" : ""}`, `asks for ${asked}`)
  registry.dispose()
}

/** A declared error is a failure of the atom. An error of the transport is a defect, since its type isn't declared. */
export const keepsErrors = (kind: "right" | "declared" | "undeclared") => {
  asked = []
  answer = kind
  const { registry, settle } = makeRegistry()
  const atom: Atom.Atom<AsyncResult.AsyncResult<number, string>> = ApiClient.query("group", "get", {
    params: { id: "a" },
    headers: {}
  })
  registry.mount(atom)
  settle()
  const result = registry.get(atom)
  answer = "right"
  check(asked.join() === "http://a.test/a", `asks for ${asked}`)
  if (result._tag !== "Failure") {
    check(kind === "right" && result._tag === "Success" && result.value === 1, `${kind}: ${result._tag}`)
  } else if (kind === "declared") {
    check(Cause.squash(result.cause) === "no" && !Cause.hasDies(result.cause), `${result.cause}`)
  } else {
    check(kind === "undeclared" && Cause.hasDies(result.cause) && !Cause.hasFails(result.cause), `${result.cause}`)
  }
  registry.dispose()
}
