// `Jwt.verify` compares `exp`, `nbf` and `iat` with the clock cut to whole seconds, while RFC 7519 lets them have a
// fraction, and `clockTolerance` and `maxTokenAge` are durations that can have one too. A token whose `exp` is 10.5 is
// accepted at 10.9 seconds with no tolerance, though the docs call `exp` exclusive and the tolerance zero by default.
// Other libraries, such as jose, cut the clock too, and the error is always less than a second.
import * as Clock from "effect/Clock"
import * as Mac from "effect/crypto/Mac"
import * as SecureRandom from "effect/crypto/SecureRandom"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Jwk from "effect/jose/Jwk"
import * as Jwt from "effect/jose/Jwt"
import * as Layer from "effect/Layer"
import * as Schema from "effect/Schema"
import * as TestClock from "effect/testing/TestClock"

const isAccepted = await Effect.gen(function*() {
  const key = yield* Jwk.importSecret(yield* Jwk.generateSecret("HS256"), "HS256")
  const token = yield* Jwt.sign(Schema.Struct({ exp: Schema.Finite }), { exp: 10.5 }, key)
  yield* TestClock.setTime(10_900)
  const exit = yield* Effect.exit(Jwt.verify(Schema.Struct({}), token, key))
  return { at: yield* Clock.currentTimeMillis, isAccepted: Exit.isSuccess(exit) }
}).pipe(
  Effect.provide([Mac.layerWebCrypto.pipe(Layer.provideMerge(SecureRandom.layerWebCrypto)), TestClock.layer()]),
  Effect.runPromise
)
console.log("a token that expires at 10500 ms:", isAccepted)
process.exitCode = isAccepted.isAccepted ? 1 : 0
