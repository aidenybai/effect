// `::` in the path of an `HttpApiEndpoint` is an escaped colon: the server answers `/users/1:cancel` for
// `/users/:id::cancel`, and the test "allows omitted params, ..., literal suffixes" lists the path as "escaped". The
// client that is derived from the same API sends both colons, so the handler gets the id `1:`, and for a colon that
// doesn't follow a parameter the server answers 404. The OpenAPI document has both colons too.
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as HttpApi from "effect/http-api/HttpApi"
import * as HttpApiBuilder from "effect/http-api/HttpApiBuilder"
import * as HttpApiClient from "effect/http-api/HttpApiClient"
import * as HttpApiEndpoint from "effect/http-api/HttpApiEndpoint"
import * as HttpApiGroup from "effect/http-api/HttpApiGroup"
import * as OpenApi from "effect/http-api/OpenApi"
import * as FetchHttpClient from "effect/http/FetchHttpClient"
import * as HttpRouter from "effect/http/HttpRouter"
import * as HttpServer from "effect/http/HttpServer"
import * as Layer from "effect/Layer"
import * as Schema from "effect/Schema"

const call = async (path: "/users/:id::cancel" | "/users::all/:id") => {
  const api = HttpApi.make("api").add(
    HttpApiGroup.make("users").add(
      HttpApiEndpoint.post("run", path, { params: { id: Schema.String }, success: Schema.String })
    )
  )
  const { dispose, handler } = HttpRouter.toWebHandler(
    HttpApiBuilder.layer(api).pipe(
      Layer.provide(
        HttpApiBuilder.group(
          api,
          "users",
          (handlers) => handlers.handle("run", ({ params }) => Effect.succeed(params.id))
        )
      ),
      Layer.provideMerge(HttpServer.layerServices)
    ),
    { disableLogger: true }
  )
  const exit = await HttpApiClient.make(api, { baseUrl: "http://localhost" }).pipe(
    Effect.flatMap((client) => client.users.run({ params: { id: "1" } })),
    Effect.provide(FetchHttpClient.layer),
    Effect.provideService(FetchHttpClient.Fetch, ((input, init) => handler(new Request(input, init))) as typeof fetch),
    Effect.runPromiseExit
  )
  await dispose()
  const id = Exit.isSuccess(exit) ? exit.value : "no answer"
  console.log(`${path}: the handler got ${id}, and OpenAPI has ${Object.keys(OpenApi.fromApi(api).paths)}`)
  return id
}

const ids = [await call("/users/:id::cancel"), await call("/users::all/:id")]
process.exitCode = ids.every((id) => id === "1") ? 0 : 1
