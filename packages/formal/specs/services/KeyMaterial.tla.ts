// @heap 4000
// @timeout 600
// @mutant crypto/internal/key.ts :: Effect.succeed(makeBytes<K>(proto, algorithm, copyBytes(bytes))) => Effect.succeed(makeBytes<K>(proto, algorithm, bytes))
// @mutant crypto/internal/key.ts :: return { _id: label, algorithm: this.algorithm.name } => return { _id: label, algorithm: this.algorithm.name, bytes: (material(this) as any).bytes }
// @mutant crypto/internal/key.ts :: if (cryptoKey.type !== expected.type) return => if (cryptoKey.type === "none") return
// @mutant crypto/internal/der.ts :: if (size === 0 || size > 3 || => if (size === 0 || size > 1 ||
// @mutant crypto/internal/der.ts :: ? [0x81, n] => ? [n]
// @mutant crypto/KeyFormat.ts :: || match[3] !== label) => )
// @mutant crypto/KeyFormat.ts :: if (data.d !== undefined) return "A public JWK cannot contain d" => if (data.d === null) return ""
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Cause from "effect/Cause"
import * as Aead from "effect/crypto/Aead"
import * as Cipher from "effect/crypto/Cipher"
import type * as CryptoError from "effect/crypto/CryptoError"
import * as Digest from "effect/crypto/Digest"
import * as KeyAgreement from "effect/crypto/KeyAgreement"
import * as KeyFormat from "effect/crypto/KeyFormat"
import * as KeyWrap from "effect/crypto/KeyWrap"
import * as Mac from "effect/crypto/Mac"
import * as Signature from "effect/crypto/Signature"
import * as WebCrypto from "effect/crypto/WebCrypto"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import { World } from "../../src/World.ts"
import { check, getProblem } from "./Problems.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

const world = new World()

/** What `importKey` was last called with. No key comes out of it. */
type Input = { readonly format: string; readonly data: unknown }
let imported = undefined as Input | undefined

const crypto = {
  subtle: {
    importKey: (format: string, data: unknown) => {
      imported = { format, data }
      return new Promise<never>(() => {})
    }
  }
} as unknown as typeof globalThis.crypto

/** The value, the name of the reason, or what the effect asks WebCrypto to import. */
const run = <A>(effect: Effect.Effect<A, CryptoError.CryptoError>) => {
  imported = undefined
  const fiber = world.fork(Effect.provideService(effect, WebCrypto.WebCrypto, crypto))
  const exit = fiber.pollUnsafe()
  const input = imported as Input | undefined
  imported = undefined
  world.tasks = []
  if (exit === undefined) return { input }
  if (Exit.isSuccess(exit)) return { value: exit.value }
  const error = Cause.squash(exit.cause) as CryptoError.CryptoError
  return { reason: error.reason._tag }
}

const algorithms = {
  aes128Gcm: Aead.aes128Gcm,
  aes256Gcm: Aead.aes256Gcm,
  chacha: Aead.chacha20Poly1305,
  aes128Ctr: Cipher.aes128Ctr,
  aes256Cbc: Cipher.aes256Cbc,
  aes128Kw: KeyWrap.aes128Kw,
  aes256Kw: KeyWrap.aes256Kw,
  hmac: Mac.hmacSha256
} as const

type Name = keyof typeof algorithms

const makeKey = (name: Name, bytes: Uint8Array): Effect.Effect<KeyFormat.SecretKey, CryptoError.CryptoError> => {
  switch (name) {
    case "aes128Gcm":
    case "aes256Gcm":
    case "chacha":
      return Aead.key(algorithms[name], bytes)
    case "aes128Ctr":
    case "aes256Cbc":
      return Cipher.key(algorithms[name], bytes)
    case "aes128Kw":
    case "aes256Kw":
      return KeyWrap.key(algorithms[name], bytes)
    case "hmac":
      return Mac.key(algorithms[name], bytes)
  }
}

const toBytes = (key: KeyFormat.SecretKey): Effect.Effect<Uint8Array, CryptoError.CryptoError> =>
  Aead.isKey(key)
    ? Aead.toBytes(key)
    : Cipher.isKey(key)
    ? Cipher.toBytes(key)
    : Mac.isKey(key)
    ? Mac.toBytes(key)
    : KeyWrap.toBytes(key)

/** A key has the length of its algorithm, keeps its own bytes, and shows none of them. */
export const keepsBytes = (name: Name, length: 0 | 1 | 15 | 16 | 17 | 31 | 32 | 33) => {
  const bytes = new Uint8Array(length).fill(199)
  const { reason, value: key } = run(makeKey(name, bytes))
  const isLength = name === "hmac"
    ? length > 0
    : length === (algorithms[name] as { readonly keyLength: number }).keyLength
  check(isLength ? key !== undefined : reason === "InvalidKey", `${name} of ${length} bytes: ${reason}`)
  if (key === undefined) return
  bytes[0] = 0
  const first = run(toBytes(key)).value!
  check(first.length === length && first.every((byte) => byte === 199), "changed from outside")
  first[0] = 0
  check(run(toBytes(key)).value![0] === 199, "changed through its copy")
  const texts = [String(key), JSON.stringify(key), JSON.stringify(Object.entries(key))]
  check(texts.every((text) => !text.includes("199")), `shows its bytes: ${texts}`)
}

/** A `CryptoKey` has to be of the kind, the algorithm, the length and the usages. */
export const checksCryptoKey = (
  name: "aes128Gcm" | "aes256Cbc" | "aes256Kw" | "hmac",
  type: "secret" | "private",
  other: "nothing" | "name" | "size" | "usage" | "every usage" | "object"
) => {
  const [algorithm, usages] = name === "aes128Gcm"
    ? ["AES-GCM", ["encrypt", "decrypt"]] as const
    : name === "aes256Cbc"
    ? ["AES-CBC", ["encrypt", "decrypt"]] as const
    : name === "aes256Kw"
    ? ["AES-KW", ["wrapKey", "unwrapKey"]] as const
    : ["HMAC", ["sign", "verify"]] as const
  const length = (name === "aes128Gcm" ? 128 : 256) + (other === "size" ? 64 : 0)
  const cryptoKey = (other === "object" ? {} : {
    type,
    extractable: false,
    algorithm: {
      name: other === "name" ? "AES-CTR" : algorithm,
      length,
      hash: { name: other === "size" ? "SHA-1" : "SHA-256" }
    },
    usages: other === "usage" ? usages.slice(1) : other === "every usage" ? [] : usages
  }) as unknown as WebCrypto.CryptoKey
  const { reason, value } = run<object>(
    name === "aes128Gcm"
      ? Aead.fromCryptoKey(Aead.aes128Gcm, cryptoKey)
      : name === "aes256Cbc"
      ? Cipher.fromCryptoKey(Cipher.aes256Cbc, cryptoKey)
      : name === "aes256Kw"
      ? KeyWrap.fromCryptoKey(KeyWrap.aes256Kw, cryptoKey)
      : Mac.fromCryptoKey(Mac.hmacSha256, cryptoKey)
  )
  check(type === "secret" && other === "nothing" ? value !== undefined : reason === "InvalidKey", `${name}: ${reason}`)
  if (value === undefined) return
  check(run(toBytes(value as KeyFormat.SecretKey)).reason === "NotExtractable", "gives the bytes of a CryptoKey")
}

const joseNames: Record<Name, string> = {
  aes128Gcm: "A128GCM",
  aes256Gcm: "A256GCM",
  chacha: "C20P",
  aes128Ctr: "A128CTR",
  aes256Cbc: "A256CBC",
  aes128Kw: "A128KW",
  aes256Kw: "A256KW",
  hmac: "HS256"
}

/** A secret key goes through a JWK, and the JWK of another algorithm or length isn't one. */
export const readsSecretJwk = (
  name: Name,
  other: Name | undefined,
  kty: "oct" | "RSA" | undefined,
  hasKey: boolean
) => {
  const length = name === "aes128Gcm" || name === "aes128Ctr" || name === "aes128Kw" ? 16 : 32
  const { value: key } = run(makeKey(name, new Uint8Array(length).fill(199)))
  const { value } = run<object>(KeyFormat.encode(KeyFormat.jwk, key!))
  const { k } = value as KeyFormat.JsonWebKey
  const jwk = {
    ...(kty === undefined ? {} : { kty }),
    ...(other === undefined ? {} : { alg: joseNames[other] }),
    ...(hasKey ? { k } : {})
  }
  const result = run<KeyFormat.SecretKey>(
    KeyFormat.decodeSecret(KeyFormat.jwk, algorithms[name] as KeyFormat.SecretAlgorithm, jwk)
  )
  const isRight = kty !== "RSA" && hasKey && (other === undefined || other === name)
  check(
    isRight ? result.value !== undefined : result.reason === "InvalidKey",
    `${JSON.stringify(jwk)}: ${result.reason}`
  )
  if (result.value === undefined) return
  const bytes = run(toBytes(result.value)).value!
  check(bytes.length === length && bytes.every((byte) => byte === 199), "another key")
}

const asymmetric = {
  ed25519: { algorithm: Signature.ed25519, kty: "OKP", crv: "Ed25519", alg: "EdDSA" },
  p256: { algorithm: Signature.ecdsaP256, kty: "EC", crv: "P-256", alg: "ES256" },
  ecdh: { algorithm: KeyAgreement.ecdhP256, kty: "EC", crv: "P-256", alg: "ECDH-ES" },
  rsa: {
    algorithm: Signature.rsaPss({ hash: Digest.sha256, modulusLength: 2048 }),
    kty: "RSA",
    crv: undefined,
    alg: "PS256"
  },
  oaep: { algorithm: KeyWrap.rsaOaepSha256, kty: "RSA", crv: undefined, alg: "RSA-OAEP-256" }
} as const

type Pair = keyof typeof asymmetric

/** Only the members of the key reach WebCrypto, never a private one for a public key. */
export const checksJwk = (name: Pair, source: Pair, isPrivate: boolean, hasPrivate: boolean, hasMetadata: boolean) => {
  const { algorithm } = asymmetric[name]
  const { alg, crv, kty } = asymmetric[source]
  const jwk = {
    kty,
    ...(crv === undefined ? {} : { crv }),
    x: "AA",
    ...(hasPrivate ? { d: "secret" } : {}),
    ...(hasMetadata ? { alg, use: "other", key_ops: ["other"], ext: false, kid: "id" } : {})
  }
  const { input, reason } = run<object>(
    isPrivate
      ? KeyFormat.decodePrivate(KeyFormat.jwk, algorithm, jwk)
      : KeyFormat.decodePublic(KeyFormat.jwk, algorithm, jwk)
  )
  const isSame = kty === asymmetric[name].kty && crv === asymmetric[name].crv &&
    (!hasMetadata || alg === asymmetric[name].alg)
  check(
    isSame && isPrivate === hasPrivate ? input !== undefined : reason === "InvalidKey",
    `${source} as ${name}: ${reason}`
  )
  if (input === undefined) return
  const members = Object.keys(input.data as object).sort().join()
  check(members === [...(crv === undefined ? [] : ["crv"]), ...(isPrivate ? ["d"] : []), "kty", "x"].join(), members)
}

/** DER of any length, written by the rules of X.690. */
const der = (tag: number, contents: ReadonlyArray<number>) => {
  const { length } = contents
  return [
    tag,
    ...(length < 128 ? [length] : length < 256 ? [129, length] : [130, Math.floor(length / 256), length % 256]),
    ...contents
  ]
}

const version0 = [2, 1, 0]
const rsaAlgorithm = [48, 13, 6, 9, 42, 134, 72, 134, 247, 13, 1, 1, 1, 5, 0]
const curves = {
  "P-256": [6, 8, 42, 134, 72, 206, 61, 3, 1, 7],
  "P-384": [6, 5, 43, 129, 4, 0, 34]
}
const ecAlgorithm = der(48, [6, 7, 42, 134, 72, 206, 61, 2, 1, ...curves["P-256"]])

/** PKCS#1 gets its envelope, whatever its length. */
export const wrapsPkcs1 = (
  length: 0 | 1 | 100 | 105 | 106 | 124 | 127 | 128 | 230 | 233 | 252 | 255 | 256 | 300,
  problem: "nothing" | "cut" | "more" | "tag" | "algorithm"
) => {
  const pkcs1 = der(problem === "tag" ? 4 : 48, Array.from({ length }, (_, i) => i % 251))
  const data = Uint8Array.from(problem === "cut" ? pkcs1.slice(0, -1) : problem === "more" ? [...pkcs1, 0] : pkcs1)
  const { input, reason } = run<object>(
    KeyFormat.decodePrivate(
      KeyFormat.pkcs1,
      problem === "algorithm" ? Signature.ecdsaP256 : asymmetric.rsa.algorithm,
      data
    )
  )
  if (problem !== "nothing") return check(reason === "InvalidKey", `${problem}: ${reason}`)
  const expected = der(48, [...version0, ...rsaAlgorithm, ...der(4, pkcs1)])
  check(input?.format === "pkcs8" && String(input.data) === String(expected), `${length} bytes: ${input?.data}`)
}

/** SEC1 gets the envelope of its curve, without the curve inside. */
export const wrapsSec1 = (
  curve: "P-256" | "P-384" | undefined,
  hasPoint: boolean,
  problem: "nothing" | "version" | "key" | "cut" | "more"
) => {
  const version = [2, 1, 1]
  const key = der(4, new Array<number>(32).fill(9))
  const point = der(0xa1, der(3, new Array<number>(66).fill(7)))
  const sec1 = der(48, [
    ...(problem === "version" ? der(4, [1]) : version),
    ...(problem === "key" ? der(2, [1]) : key),
    ...(curve === undefined ? [] : der(0xa0, curves[curve])),
    ...(hasPoint ? point : [])
  ])
  const data = Uint8Array.from(problem === "cut" ? sec1.slice(0, -1) : problem === "more" ? [...sec1, 0] : sec1)
  const { input, reason } = run<object>(KeyFormat.decodePrivate(KeyFormat.sec1, Signature.ecdsaP256, data))
  if (problem !== "nothing" || curve === "P-384") return check(reason === "InvalidKey", `${problem}: ${reason}`)
  if (!hasPoint) return check(reason === "Unsupported", `no point: ${reason}`)
  const expected = der(48, [...version0, ...ecAlgorithm, ...der(4, der(48, [...version, ...key, ...point]))])
  check(input?.format === "pkcs8" && String(input.data) === String(expected), `${input?.data}`)
}

/** One PEM block with the right label, in either kind of lines. */
export const readsPem = (
  length: 1 | 2 | 48 | 49 | 100,
  isDos: boolean,
  problem: "nothing" | "begin" | "end" | "two" | "text" | "line" | "space"
) => {
  const bytes = Uint8Array.from({ length }, (_, i) => i)
  const base64 = btoa(String.fromCharCode(...bytes))
  const lines = base64.length > 64 ? [base64.slice(0, 64), base64.slice(64)] : [base64]
  const block = [
    `-----BEGIN ${problem === "begin" ? "PRIVATE KEY" : "PUBLIC KEY"}-----`,
    ...lines,
    ...(problem === "line" ? ["*"] : []),
    `-----END ${problem === "end" ? "PRIVATE KEY" : "PUBLIC KEY"}-----`
  ].join(isDos ? "\r\n" : "\n")
  const text = problem === "two"
    ? `${block}\n${block}`
    : problem === "text"
    ? `a\n${block}`
    : problem === "space"
    ? ` ${block}\n\n`
    : block
  const { input, reason } = run<object>(
    KeyFormat.decodePublic(KeyFormat.pem(KeyFormat.spki), Signature.ecdsaP256, text)
  )
  check(
    problem === "nothing" || problem === "space"
      ? input?.format === "spki" && String(input.data) === String(bytes)
      : reason === "InvalidKey",
    `${problem}: ${reason}`
  )
}

/** The laws share no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => getProblem()

export const isRight = () => getProblem() === ""
