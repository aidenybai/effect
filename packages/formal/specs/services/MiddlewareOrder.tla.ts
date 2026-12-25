// @heap 4000
// @timeout 600
// @mutant http-api/HttpApiBuilder.ts :: for (const key_ of endpoint.middlewares) { => for (const key_ of [...endpoint.middlewares].reverse()) {
// @mutant http-api/HttpApiClient.ts :: middlewareKeys.length - 1 => 0
// @mutant graphql/GraphQLClient.ts :: [...group.middlewares, ...operation.middlewares] => [...operation.middlewares, ...group.middlewares]
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebBuffers.ts"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as GraphQL from "effect/graphql/GraphQL"
import * as GraphQLClient from "effect/graphql/GraphQLClient"
import * as GraphQLGroup from "effect/graphql/GraphQLGroup"
import * as GraphQLMiddleware from "effect/graphql/GraphQLMiddleware"
import * as GraphQLProtocol from "effect/graphql/GraphQLProtocol"
import * as HttpApi from "effect/http-api/HttpApi"
import * as HttpApiBuilder from "effect/http-api/HttpApiBuilder"
import * as HttpApiClient from "effect/http-api/HttpApiClient"
import * as HttpApiEndpoint from "effect/http-api/HttpApiEndpoint"
import * as HttpApiGroup from "effect/http-api/HttpApiGroup"
import * as HttpApiMiddleware from "effect/http-api/HttpApiMiddleware"
import * as Headers from "effect/http/Headers"
import * as HttpClient from "effect/http/HttpClient"
import type { HttpClientResponse } from "effect/http/HttpClientResponse"
import * as HttpRouter from "effect/http/HttpRouter"
import * as HttpServer from "effect/http/HttpServer"
import { HttpServerRequest } from "effect/http/HttpServerRequest"
import * as HttpServerResponse from "effect/http/HttpServerResponse"
import * as Layer from "effect/Layer"
import * as References from "effect/References"
import * as Schema from "effect/Schema"
import * as Scope from "effect/Scope"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { check, getProblem } from "./Problems.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws share no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => getProblem()

export const isRight = () => getProblem() === ""

type Name = "a" | "b" | "c"
const names: ReadonlyArray<Name> = ["a", "b", "c"]

let log: Array<string> = []
/** The middleware that answers itself, without the ones inside. */
let stops: Name | undefined = undefined as Name | undefined

class A extends HttpApiMiddleware.Service<A>()("A", { requiredForClient: true }) {}
class B extends HttpApiMiddleware.Service<B>()("B", { requiredForClient: true }) {}
class C extends HttpApiMiddleware.Service<C>()("C", { requiredForClient: true }) {}
const middleware = { a: A, b: B, c: C }

/** Where a middleware is attached. An endpoint that comes after `middleware` doesn't get it. */
type Level = "endpoint" | "group" | "api" | "none"

/** Its type doesn't tell the middleware, since the laws attach every selection. */
const attach = <T>(self: T, tags: Record<Name, unknown>, selected: ReadonlyArray<Name>): T =>
  selected.reduce((self: any, name) => self.middleware(tags[name]), self)

const makeApi = (levels: Record<Name, Level>) => {
  const at = <T>(level: Level, self: T) => attach(self, middleware, names.filter((name) => levels[name] === level))
  const endpoint = at("endpoint", HttpApiEndpoint.get("first", "/first"))
  const group = at("group", HttpApiGroup.make("group").add(endpoint))
    .add(HttpApiEndpoint.get("afterGroup", "/after-group"))
  return at("api", HttpApi.make("api").add(group))
    .add(HttpApiGroup.make("other").add(HttpApiEndpoint.get("afterApi", "/after-api")))
}

type Endpoint = "first" | "afterGroup" | "afterApi"

/** The last one that was attached is the outermost, so the API comes before the group and the group before the endpoint. */
const expect = (levels: Record<Name, Level>, endpoint: Endpoint, stop: "b" | undefined) => {
  const known: ReadonlyArray<Level> = endpoint === "first"
    ? ["api", "group", "endpoint"]
    : endpoint === "afterGroup"
    ? ["api"]
    : []
  const order = known.flatMap((level) => names.filter((name) => levels[name] === level).reverse())
  const index = stop === undefined ? -1 : order.indexOf(stop)
  return index === -1 ? [...order, "handler"].join() : order.slice(0, index + 1).join()
}

const handler = () =>
  Effect.sync(() => {
    log.push("handler")
  })

const serve = (name: Name) => (effect: Effect.Effect<HttpServerResponse.HttpServerResponse, any, any>) =>
  Effect.suspend(() => {
    log.push(name)
    return stops === name ? Effect.succeed(HttpServerResponse.empty()) : effect
  })

const paths = { first: "/first", afterGroup: "/after-group", afterApi: "/after-api" }

export const servesInOrder = (a: Level, b: Level, c: Level, endpoint: Endpoint, stop: "b" | undefined) => {
  const levels = { a, b, c }
  const world = new World()
  const api = makeApi(levels)
  const router = world.sync(HttpRouter.make)
  world.sync(
    Layer.buildWithScope(
      HttpApiBuilder.layer(api).pipe(
        Layer.provide(Layer.mergeAll(
          HttpApiBuilder.group(
            api,
            "group",
            (handlers) => handlers.handle("first", handler).handle("afterGroup", handler)
          ),
          HttpApiBuilder.group(api, "other", (handlers) => handlers.handle("afterApi", handler))
        )),
        Layer.provide(Layer.mergeAll(
          Layer.succeed(A, serve("a")),
          Layer.succeed(B, serve("b")),
          Layer.succeed(C, serve("c")),
          HttpServer.layerServices,
          Layer.succeed(HttpRouter.HttpRouter, router)
        ))
      ),
      Scope.makeUnsafe()
    )
  )
  stops = stop
  log = []
  const url = paths[endpoint]
  const exit = world.syncExit(
    Effect.scoped(
      router.asHttpEffect() as Effect.Effect<HttpServerResponse.HttpServerResponse, unknown, HttpServerRequest>
    ).pipe(
      Effect.provideService(
        HttpServerRequest,
        { method: "GET", url, originalUrl: url, headers: Headers.empty } as HttpServerRequest
      ),
      Effect.provideService(References.TracerEnabled, false)
    )
  )
  stops = undefined
  check(exit._tag === "Success" && exit.value.status === 204, `${exit}`)
  check(log.join() === expect(levels, endpoint, stop), `${log}, not ${expect(levels, endpoint, stop)}`)
}

export const callsInOrder = (a: Level, b: Level, c: Level, endpoint: Endpoint, stop: "b" | undefined) => {
  const levels = { a, b, c }
  const world = new World()
  const respond = (request: unknown) =>
    ({
      request,
      status: 204,
      headers: {},
      text: Effect.succeed(""),
      arrayBuffer: Effect.succeed(new ArrayBuffer(0))
    }) as unknown as HttpClientResponse
  const http = HttpClient.make((request) => Effect.as(handler(), respond(request)))
  const call = (name: Name): HttpApiMiddleware.HttpApiMiddlewareClient<never, never, never> => ({ next, request }) =>
    Effect.suspend(() => {
      log.push(name)
      return stops === name ? Effect.succeed(respond(request)) : next(request)
    })
  const client = world.sync(
    HttpApiClient.make(makeApi(levels), { baseUrl: "http://a.test" }).pipe(
      Effect.provide(Layer.mergeAll(
        HttpApiMiddleware.layerClient(A, call("a")),
        HttpApiMiddleware.layerClient(B, call("b")),
        HttpApiMiddleware.layerClient(C, call("c"))
      )),
      Effect.provideService(HttpClient.HttpClient, http)
    )
  )
  stops = stop
  log = []
  const exit = world.syncExit(endpoint === "afterApi" ? client.other.afterApi() : client.group[endpoint]())
  stops = undefined
  check(exit._tag === "Success", `${exit}`)
  check(log.join() === expect(levels, endpoint, stop), `${log}, not ${expect(levels, endpoint, stop)}`)
}

class GraphA extends GraphQLMiddleware.Service<GraphA>()("GraphA") {}
class GraphB extends GraphQLMiddleware.Service<GraphB>()("GraphB") {}
class GraphC extends GraphQLMiddleware.Service<GraphC>()("GraphC") {}
const graph = { a: GraphA, b: GraphB, c: GraphC }

const result = Schema.Struct({ value: Schema.Number })
const answer = { data: { value: 1 } }

/** Those of the group are outside those of the operation, and each kind runs in the order attached. */
export const asksInOrder = (
  a: "operation" | "group" | "both" | "none",
  b: "operation" | "group" | "none",
  c: "operation" | "group" | "none",
  isSubscription: boolean,
  stop: Name | undefined
) => {
  const levels = { a, b, c }
  const at = (level: "operation" | "group") => names.filter((name) => levels[name] === level || levels[name] === "both")
  const world = new World()
  const implement = (name: Name): GraphQLMiddleware.Implementation => ({
    execute: ({ next, request }) =>
      Effect.suspend(() => {
        log.push(name)
        return stop === name ? Effect.succeed(answer) : next(request)
      }),
    subscribe: ({ next, request }) =>
      Stream.suspend(() => {
        log.push(name)
        return stop === name ? Stream.succeed(answer) : next(request)
      })
  })
  const protocol = GraphQLProtocol.GraphQLProtocol.of({
    execute: () => Effect.as(handler(), { body: answer }),
    subscribe: () => Stream.fromEffect(Effect.as(handler(), { body: answer }))
  })
  const services = Context.make(GraphQLProtocol.GraphQLProtocol, protocol).pipe(
    Context.add(GraphA, implement("a")),
    Context.add(GraphB, implement("b")),
    Context.add(GraphC, implement("c"))
  )
  log = []
  const exit = isSubscription
    ? world.syncExit(
      GraphQLClient.make(attach(
        GraphQLGroup.make(
          attach(
            GraphQL.subscription("Watch", { document: "subscription Watch{value}", result }),
            graph,
            at("operation")
          )
        ),
        graph,
        at("group")
      )).pipe(Effect.flatMap((client) => Stream.runCollect(client.Watch())), Effect.provideContext(services))
    )
    : world.syncExit(
      GraphQLClient.make(attach(
        GraphQLGroup.make(
          attach(GraphQL.query("Get", { document: "query Get{value}", result }), graph, at("operation"))
        ),
        graph,
        at("group")
      )).pipe(Effect.flatMap((client) => client.Get()), Effect.provideContext(services))
    )
  const order = [...at("group"), ...at("operation")]
  const index = stop === undefined ? -1 : order.indexOf(stop)
  const expected = index === -1 ? [...order, "handler"] : order.slice(0, index + 1)
  check(exit._tag === "Success", `${exit}`)
  check(log.join() === expected.join(), `${log}, not ${expected}`)
}
