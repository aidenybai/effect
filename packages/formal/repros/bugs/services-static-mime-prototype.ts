// `HttpStaticServer` serves a file with an unknown extension as `application/octet-stream`. It looks the extension up
// in a plain object, so for `file.constructor` and `file.__proto__` it finds what every object inherits, and sends
// `content-type: function Object() { [native code] }`. `mimeTypes` is typed as a `Record<string, string>`, and a header
// as a string.
import * as Effect from "effect/Effect"
import * as FileSystem from "effect/FileSystem"
import * as HttpEffect from "effect/http/HttpEffect"
import * as HttpPlatform from "effect/http/HttpPlatform"
import * as HttpServerResponse from "effect/http/HttpServerResponse"
import * as HttpStaticServer from "effect/http/HttpStaticServer"
import * as Layer from "effect/Layer"
import * as Path from "effect/Path"

const services = Layer.mergeAll(
  Path.layer,
  FileSystem.layerNoop({ stat: () => Effect.succeed({ type: "File", size: 4n } as unknown as FileSystem.File.Info) }),
  Layer.succeed(
    HttpPlatform.HttpPlatform,
    {
      fileResponse: () => Effect.succeed(HttpServerResponse.text("text"))
    } as unknown as HttpPlatform.HttpPlatform["Service"]
  )
)

const contentType = (name: string) =>
  Effect.gen(function*() {
    const app = yield* HttpStaticServer.make({ root: "/root" })
    const response = yield* Effect.promise(() => HttpEffect.toWebHandler(app)(new Request(`http://localhost/${name}`)))
    return response.headers.get("content-type")
  }).pipe(Effect.provide(services), Effect.runPromise)

const unknown = await contentType("file.unknown")
const inherited = await contentType("file.constructor")
console.log(`file.unknown: ${unknown}\nfile.constructor: ${inherited}`)
process.exitCode = inherited === unknown ? 0 : 1
