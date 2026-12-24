// A pre-response handler runs just before the response is sent, and may fail with an `HttpServerError`. With a middleware
// its failure becomes a 500 (a test says so), but without one nothing is sent at all: the promise of `toWebHandler` never
// settles, and a request to the Node server hangs until the client gives up.
import * as Effect from "effect/Effect"
import * as HttpEffect from "effect/http/HttpEffect"
import * as HttpServerError from "effect/http/HttpServerError"
import * as HttpServerResponse from "effect/http/HttpServerResponse"

const app = Effect.as(
  HttpEffect.appendPreResponseHandler((request) =>
    Effect.fail(
      new HttpServerError.HttpServerError({
        reason: new HttpServerError.InternalError({ request, description: "the handler failed" })
      })
    )
  ),
  HttpServerResponse.text("ok")
)

const status = (handler: (request: Request) => Promise<Response>) =>
  Promise.race([
    handler(new Request("http://localhost/")).then((response) => `status ${response.status}`),
    new Promise<string>((resolve) => setTimeout(() => resolve("no answer after a second"), 1000))
  ])

const withMiddleware = await status(HttpEffect.toWebHandler(app, (self) => self))
const without = await status(HttpEffect.toWebHandler(app))
console.log(`with a middleware: ${withMiddleware}\nwithout: ${without}`)
process.exitCode = without === withMiddleware ? 0 : 1
