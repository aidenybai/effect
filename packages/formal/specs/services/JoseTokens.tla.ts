// @heap 4000
// @timeout 600
// @mutant jose/Jws.ts :: if (parsed.protectedHeader.alg !== key.algorithm) return yield* algorithmNotAllowed => void 0
// @mutant jose/Jws.ts :: if (key.algorithm !== alg) return yield* algorithmNotAllowed => void 0
// @mutant jose/Jws.ts :: signingInput: utf8(`${header}.${payload}`) => signingInput: utf8(`${payload}`)
// @mutant jose/Jwt.ts :: exp <= now - tolerance => exp < now - tolerance
// @mutant jose/Jwt.ts :: if (iat > now + tolerance) => if (iat > now + tolerance + 9)
// @mutant jose/internal/compact.ts :: "AEIMQUYcgkosw048".includes(last) => last !== ""
// @mutant jose/Jwks.ts :: (key.use === undefined || key.use === "sig") && => true &&
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Cause from "effect/Cause"
import * as Context from "effect/Context"
import * as Aead from "effect/crypto/Aead"
import * as CryptoError from "effect/crypto/CryptoError"
import * as Mac from "effect/crypto/Mac"
import * as SecureRandom from "effect/crypto/SecureRandom"
import * as Signature from "effect/crypto/Signature"
import * as WebCrypto from "effect/crypto/WebCrypto"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as JoseError from "effect/jose/JoseError"
import * as Jwe from "effect/jose/Jwe"
import type * as Jwk from "effect/jose/Jwk"
import * as Jwks from "effect/jose/Jwks"
import * as Jws from "effect/jose/Jws"
import * as Jwt from "effect/jose/Jwt"
import * as Redacted from "effect/Redacted"
import * as Schema from "effect/Schema"
import { World } from "../../src/World.ts"
import { check, getProblem } from "./Problems.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

const world = new World()

/** A tag that depends on every byte and its place, instead of a cryptographic one. */
const tagOf = (secret: number, data: Uint8Array, length: number) => {
  const tag = new Uint8Array(length).fill(secret)
  let sum = secret
  for (let i = 0; i < data.length; i++) {
    sum = (sum * 31 + data[i] + 1) % 65_521
    tag[i % length] = (tag[i % length] + sum) % 256
  }
  tag[0] = sum % 256
  tag[1] = Math.floor(sum / 256)
  return tag
}

const areEqual = (left: Uint8Array, right: Uint8Array) =>
  left.length === right.length && left.every((byte, i) => byte === right[i])

const keyByte = (key: Mac.Key | Aead.Key) =>
  world.sync("implementation" in key.algorithm ? Aead.toBytes(key as Aead.Key) : Mac.toBytes(key as Mac.Key))[0]

const idOf = (key: object) => (key as { readonly id: number }).id

const services = Context.make(
  Mac.Mac,
  Mac.Mac.of({
    generateKey: () => Effect.die("unused"),
    sign: (key, data) => Effect.succeed(tagOf(keyByte(key), data, 2)),
    verify: (key, tag, data) => Effect.succeed(areEqual(tagOf(keyByte(key), data, 2), tag))
  })
).pipe(
  Context.add(
    Signature.Signature,
    Signature.Signature.of({
      generateKeyPair: () => Effect.die("unused"),
      sign: (key, data) => Effect.succeed(tagOf(idOf(key), data, 2)),
      verify: (key, signature, data) => Effect.succeed(areEqual(tagOf(idOf(key), data, 2), signature)),
      publicKeyOf: () => Effect.die("unused")
    })
  ),
  Context.add(
    Aead.Aead,
    Aead.Aead.of({
      generateKey: () => Effect.die("unused"),
      encrypt: (key, plaintext, { aad, nonce }) => {
        const tag = tagOf(keyByte(key), Uint8Array.from([...nonce, ...aad!, ...plaintext]), 16)
        return Effect.succeed(Uint8Array.from([...plaintext, ...tag]))
      },
      decrypt: (key, sealed, { aad, nonce }) => {
        const plaintext = sealed.slice(0, -16)
        const tag = tagOf(keyByte(key), Uint8Array.from([...nonce, ...aad!, ...plaintext]), 16)
        return areEqual(tag, sealed.slice(-16)) ? Effect.succeed(plaintext) : Effect.fail(
          new CryptoError.CryptoError({
            module: "Aead",
            method: "decrypt",
            reason: new CryptoError.DecryptionFailed()
          })
        )
      }
    })
  ),
  Context.add(SecureRandom.SecureRandom, SecureRandom.make((size) => new Uint8Array(size).fill(7)))
)

type Services = Mac.Mac | Signature.Signature | Aead.Aead | SecureRandom.SecureRandom

/** Tells tla-ts that the laws change the state, which it doesn't see through the fibers. */
let running = 0

/** The value, or the name of the reason. */
const run = <A>(effect: Effect.Effect<A, Jwt.JwtError, Services>): A | string => {
  running++
  const exit = world.syncExit(Effect.provideContext(effect, services))
  running--
  if (Exit.isSuccess(exit)) return exit.value
  const error = Cause.squash(exit.cause)
  return error instanceof Error && "reason" in error
    ? (error.reason as JoseError.JoseErrorReason)._tag
    : `defect: ${error}`
}

const utf8 = (text: string) => new TextEncoder().encode(text)
const base64 = (text: string) => btoa(text).replaceAll("+", "-").replaceAll("/", "_").replaceAll("=", "")

type Algorithm = "HS256" | "HS384" | "ES256" | "EdDSA"

const secret = (algorithm: "HS256" | "HS384", id: number, kid?: string): Jwk.SecretKey<Jwk.HmacAlgorithm> => ({
  _tag: "SecretKey",
  algorithm,
  kid,
  key: world.sync(Mac.key(algorithm === "HS256" ? Mac.hmacSha256 : Mac.hmacSha384, new Uint8Array(48).fill(id)))
})

const publicKey = (algorithm: Jwk.AsymmetricAlgorithm, id: number, kid?: string): Jwk.PublicKey => ({
  _tag: "PublicKey",
  algorithm,
  kid,
  jwk: { kty: "OKP", crv: "Ed25519", x: "" },
  key: { id } as unknown as Signature.PublicKey
})

const privateKey = (algorithm: Jwk.AsymmetricAlgorithm, id: number, kid?: string): Jwk.PrivateKey => ({
  _tag: "PrivateKey",
  algorithm,
  kid,
  key: { id } as unknown as Signature.PrivateKey
})

const signingKey = (algorithm: Algorithm, id: number, kid?: string): Jwk.SigningKey =>
  algorithm === "HS256" || algorithm === "HS384" ? secret(algorithm, id, kid) : privateKey(algorithm, id, kid)

const verificationKey = (algorithm: Algorithm, id: number): Jwk.VerificationKey =>
  algorithm === "HS256" || algorithm === "HS384" ? secret(algorithm, id) : publicKey(algorithm, id)

/** A token with a header that `Jws.sign` doesn't make, with the tag of the key. */
const forge = (header: string, payload: string, id: number) => {
  const input = `${base64(header)}.${base64(payload)}`
  return `${input}.${base64(String.fromCharCode(...tagOf(id, utf8(input), 2)))}`
}

/** A token has the payload, the algorithm of the key, and its ID unless the caller gives another. */
export const signs = (
  algorithm: Algorithm,
  payload: "" | "a" | "ab" | "abc",
  keyId: "key" | undefined,
  headerId: "header" | undefined,
  typ: "JWT" | undefined
) => {
  const header = { ...(headerId === undefined ? {} : { kid: headerId }), ...(typ === undefined ? {} : { typ }) }
  const token = run(Jws.sign(utf8(payload), signingKey(algorithm, 5, keyId), header))
  const verified = run(Jws.verify(token as Redacted.Redacted<string>, verificationKey(algorithm, 5)))
  check(typeof verified === "object" && areEqual(verified.payload, utf8(payload)), `${algorithm}: ${verified}`)
  if (typeof verified === "string") return
  const { protectedHeader } = verified
  check(protectedHeader.alg === algorithm, "the algorithm")
  check(protectedHeader.kid === (headerId ?? keyId), "the key ID")
  check(protectedHeader.typ === typ, "the type")
}

/**
 * The key decides the algorithm, not the token. The tag is right for the bytes of the key, as it is when somebody
 * signs with a public key as an HMAC secret.
 */
export const checksAlgorithm = (
  claimed: Algorithm | "RS256" | "none" | "NONE" | "dir" | "hs256" | "",
  algorithm: Algorithm
) => {
  const isKnown = claimed === "HS256" || claimed === "HS384" || claimed === "ES256" || claimed === "EdDSA" ||
    claimed === "RS256"
  const result = run(Jws.verify(forge(JSON.stringify({ alg: claimed }), "a", 5), verificationKey(algorithm, 5)))
  check(
    claimed === algorithm
      ? typeof result === "object"
      : result === (isKnown ? "AlgorithmNotAllowed" : "InvalidToken"),
    `${claimed} with a key for ${algorithm}: ${JSON.stringify(result)}`
  )
}

/** A token for a key set has to use an algorithm of the list, and of the key. */
export const checksList = (
  claimed: Algorithm,
  first: "ES256" | "EdDSA" | "RS256",
  second: "ES256" | "EdDSA" | undefined,
  found: "ES256" | "EdDSA"
) => {
  const algorithms = second === undefined ? [first] : [first, second]
  let asked = 0
  const jwks = Jwks.Jwks.of({
    resolve: ({ algorithm, kid }) => {
      asked++
      check(algorithm === claimed && kid === "id", "another selection")
      return Effect.succeed(publicKey(found, 5))
    }
  })
  const token = forge(JSON.stringify({ alg: claimed, kid: "id" }), "a", 5)
  const result = run(Effect.provideService(Jws.verifyWithKeySet(token, { algorithms }), Jwks.Jwks, jwks))
  const isListed = algorithms.some((algorithm) => algorithm === claimed)
  check(asked === (isListed ? 1 : 0), `asked for ${asked} keys`)
  check(isListed && found === claimed ? typeof result === "object" : result === "AlgorithmNotAllowed", `${result}`)
}

export const needsList = () => {
  const jwks = Jwks.Jwks.of({ resolve: () => Effect.die("resolved") })
  const token = forge(`{"alg":"ES256"}`, "a", 5)
  const result = run(Effect.provideService(Jws.verifyWithKeySet(token, { algorithms: [] }), Jwks.Jwks, jwks))
  check(result === "InvalidArgument", `${result}`)
}

type Change = "last" | "drop" | "padding" | "space" | "slash" | "empty" | "newline"

const change = (segment: string, kind: Change) => {
  const last = segment.charAt(segment.length - 1)
  switch (kind) {
    case "last":
      // The same bytes, for a decoder that ignores the bits left over.
      return `${segment.slice(0, -1)}${
        String.fromCharCode(last.charCodeAt(0) + (last === "9" || last === "z" ? -1 : 1))
      }`
    case "drop":
      return segment.slice(0, -1)
    case "padding":
      return `${segment}=`
    case "space":
      return ` ${segment}`
    case "slash":
      return `${segment}/`
    case "newline":
      return `${segment}\n`
    case "empty":
      return ""
  }
}

/** Only the token itself verifies: no other text does, even one with the same bytes. */
export const refusesChanges = (
  algorithm: "HS256" | "EdDSA",
  payload: "a" | "ab" | "abc",
  part: 0 | 1 | 2,
  kind: Change
) => {
  const token = Redacted.value(run(Jws.sign(utf8(payload), signingKey(algorithm, 5))) as Redacted.Redacted<string>)
  const parts = token.split(".")
  parts[part] = change(parts[part], kind)
  const result = run(Jws.verify(parts.join("."), verificationKey(algorithm, 5)))
  check(
    result === "InvalidToken" || result === "SignatureVerificationFailed" || result === "AlgorithmNotAllowed",
    `${parts.join(".")}: ${JSON.stringify(result)}`
  )
}

/** Another key doesn't verify, nor does a token with more or fewer parts. */
export const refusesOthers = (algorithm: Algorithm, count: 1 | 2 | 4 | 5) => {
  const token = Redacted.value(run(Jws.sign(utf8("a"), signingKey(algorithm, 5))) as Redacted.Redacted<string>)
  check(run(Jws.verify(token, verificationKey(algorithm, 6))) === "SignatureVerificationFailed", "another key")
  const text = `${token}.a.a`.split(".").slice(0, count).join(".")
  check(run(Jws.verify(text, verificationKey(algorithm, 5))) === "InvalidToken", `${count} parts`)
}

/** The parameters that would change what a token means are refused on both sides. */
export const refusesParameters = (name: "crit" | "b64" | "zip", isEncrypted: boolean) => {
  if (name === (isEncrypted ? "b64" : "zip")) return
  const header = { [name]: true }
  const signed = isEncrypted
    ? run(Jwe.encrypt(utf8("a"), directKey(5), header))
    : run(Jws.sign(utf8("a"), secret("HS256", 5), header))
  check(signed === "InvalidArgument", `made a token with ${name}`)
  const read = isEncrypted
    ? run(
      Jwe.decrypt(
        `${base64(`{"alg":"dir","enc":"A256GCM","${name}":1}`)}..${"A".repeat(16)}..${"A".repeat(22)}`,
        directKey(5)
      )
    )
    : run(Jws.verify(forge(`{"alg":"HS256","${name}":1}`, "a", 5), secret("HS256", 5)))
  check(read === "InvalidToken", `took a token with ${name}: ${JSON.stringify(read)}`)
}

const directKey = (id: number, kid?: string): Jwk.SecretKey<"dir"> => ({
  _tag: "SecretKey",
  algorithm: "dir",
  kid,
  key: world.sync(Aead.key(Aead.aes256Gcm, new Uint8Array(32).fill(id)))
})

export const encrypts = (text: "" | "a" | "abc", kid: "id" | undefined, isResolved: boolean) => {
  const token = run(Jwe.encrypt(utf8(text), directKey(5, kid))) as Redacted.Redacted<string>
  let headerId: string | undefined
  const result = run(Jwe.decrypt(
    token,
    isResolved
      ? (header) => {
        headerId = header.kid
        return Effect.succeed(directKey(5))
      }
      : directKey(5)
  ))
  check(typeof result === "object" && areEqual(result.plaintext, utf8(text)), `${JSON.stringify(result)}`)
  check(!isResolved || headerId === kid, `resolves the key ${headerId}`)
  check(run(Jwe.decrypt(token, directKey(6))) === "DecryptionFailed", "another key")
}

export const decryptsOnlyItself = (part: 0 | 1 | 2 | 3 | 4, kind: Change) => {
  const token = Redacted.value(run(Jwe.encrypt(utf8("ab"), directKey(5))) as Redacted.Redacted<string>)
  const parts = token.split(".")
  parts[part] = change(parts[part], part === 1 ? "slash" : kind)
  const result = run(Jwe.decrypt(parts.join("."), directKey(5)))
  check(result === "InvalidToken" || result === "DecryptionFailed", `${parts.join(".")}: ${JSON.stringify(result)}`)
}

const Claims = Schema.Struct({ name: Schema.String })

const verifyClaims = (claims: object, options: Jwt.VerifyOptions, header: object = {}) =>
  run(Jwt.verify(
    Claims,
    forge(JSON.stringify({ alg: "HS256", ...header }), JSON.stringify({ name: "a", ...claims }), 5),
    secret("HS256", 5),
    options
  ))

/** The clock counts whole seconds here: repros/undecided/services-jwt-whole-seconds.ts. */
export const checksTime = (
  clock: 1999 | 2000 | 2999 | 3000 | 4000 | 5000,
  claim: "exp" | "nbf" | "iat",
  value: 1 | 2 | 3 | 4,
  tolerance: 0 | 1000
) => {
  world.now = clock
  const result = verifyClaims({ [claim]: value }, {
    clockTolerance: tolerance,
    maxTokenAge: claim === "iat" ? 1000 : undefined
  })
  world.now = 0
  const at = value * 1000
  const isInTime = claim === "exp"
    ? clock < at + tolerance
    : at - tolerance <= clock && (claim === "nbf" || clock < at + tolerance + 2000)
  check(
    isInTime ? typeof result === "object" : result === "ClaimValidationFailed",
    `${claim} ${value} at ${clock}: ${result}`
  )
}

type Names = "a" | "ab" | "a,b" | undefined

const toNames = (names: Names) => names?.includes(",") === true ? names.split(",") : names

export const checksNames = (claim: "iss" | "aud" | "sub", value: Names, wanted: Names) => {
  if (claim === "sub" && wanted === "a,b") return
  const options = claim === "iss"
    ? { issuer: toNames(wanted) }
    : claim === "aud"
    ? { audience: toNames(wanted) }
    : { subject: wanted }
  const result = verifyClaims(value === undefined ? {} : { [claim]: toNames(value) }, options)
  const values = [toNames(value) ?? []].flat()
  // Only an audience may be a list.
  const isValid = value !== "a,b" || claim === "aud"
  const isWanted = wanted === undefined || values.some((name) => [toNames(wanted)].flat().includes(name))
  check(
    isValid && isWanted ? typeof result === "object" : result === "ClaimValidationFailed",
    `${claim} ${value}: ${result}`
  )
}

export const checksType = (
  typ: "JWT" | "jwt" | "application/jwt" | "at+jwt" | "x/jwt" | undefined,
  wanted: "JWT" | "application/JWT" | "at+jwt" | undefined
) => {
  const result = verifyClaims({}, { typ: wanted }, typ === undefined ? {} : { typ })
  const isSame = typ !== undefined && wanted !== undefined &&
    typ.toLowerCase().replace("application/", "") === wanted.toLowerCase().replace("application/", "")
  check(
    wanted === undefined || isSame ? typeof result === "object" : result === "ClaimValidationFailed",
    `${typ}: ${result}`
  )
}

/** A claim of the wrong type is an error even if nobody asks for the claim. */
export const checksTypes = (claim: "iss" | "aud" | "sub" | "exp" | "nbf" | "iat" | "jti", isRequired: boolean) => {
  const options = isRequired ? { requiredClaims: [claim] } : {}
  check(verifyClaims({ [claim]: null }, options) === "ClaimValidationFailed", `${claim} is null`)
  const isTime = claim === "exp" || claim === "nbf" || claim === "iat"
  check(typeof verifyClaims({ [claim]: isTime ? (claim === "exp" ? 9 : 0) : "a" }, options) === "object", claim)
  check(typeof verifyClaims({}, options) === (isRequired ? "string" : "object"), `no ${claim}`)
}

/** A duration that isn't a time would switch a check off. */
export const checksDurations = (
  option: "clockTolerance" | "maxTokenAge",
  value: "nan" | "infinity" | "negative" | "nanHours" | "zero"
) => {
  const input = value === "nan"
    ? NaN
    : value === "infinity"
    ? Infinity
    : value === "negative"
    ? -1
    : value === "nanHours"
    ? { hours: NaN }
    : 0
  const result = verifyClaims({ iat: 0 }, { [option]: input })
  check(value === "zero" ? typeof result === "object" : result === "InvalidArgument", `${value}: ${result}`)
}

/** Imports every key, without a look at it. */
const crypto = {
  subtle: {
    importKey: async (_format: string, _data: unknown, algorithm: object) => ({ algorithm }),
    exportKey: async () => new ArrayBuffer(32)
  }
} as unknown as typeof globalThis.crypto

/** A key of the set is used if every member that it has allows it, and only if it is the only one. */
export const selectsKey = (
  kid: "a" | "b" | undefined,
  selected: "a" | undefined,
  alg: "EdDSA" | "ES256" | undefined,
  use: "sig" | "enc" | undefined,
  operations: "verify" | "sign" | undefined,
  isDouble: boolean
) => {
  const key = {
    kty: "OKP" as const,
    crv: "Ed25519" as const,
    x: "",
    ...(kid === undefined ? {} : { kid }),
    ...(alg === undefined ? {} : { alg }),
    ...(use === undefined ? {} : { use }),
    ...(operations === undefined ? {} : { key_ops: [operations] })
  }
  const other = { kty: "EC" as const, crv: "P-256" as const, x: "", y: "", kid: "a" }
  running++
  const jwks = world.sync(Jwks.makeLocal({ keys: isDouble ? [key, other, { ...key }] : [other, key] }))
  const fiber = world.fork(
    jwks.resolve({ algorithm: "EdDSA", kid: selected }).pipe(Effect.provideService(WebCrypto.WebCrypto, crypto))
  )
  while (world.runBatch()) {
    // The key is imported by a promise, which the next call waits for.
  }
  running--
  const exit = fiber.pollUnsafe()
  const isUsable = (selected === undefined || selected === kid) && alg !== "ES256" && use !== "enc" &&
    operations !== "sign"
  const answer = exit === undefined
    ? "imports"
    : Exit.isFailure(exit)
    ? (Cause.squash(exit.cause) as JoseError.JoseError).reason._tag
    : "found"
  check(answer === (isUsable ? isDouble ? "AmbiguousKey" : "imports" : "KeyNotFound"), answer)
}

/** The laws share no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => getProblem()

export const isRight = () => getProblem() === ""
