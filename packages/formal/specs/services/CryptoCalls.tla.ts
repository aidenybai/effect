// @heap 4000
// @timeout 600
// @mutant crypto/Kdf.ts :: const maxLength = 255 * algorithm.hash.outputLength => const maxLength = 256 * algorithm.hash.outputLength
// @mutant crypto/Aead.ts :: } else if (data.length < tagLength) { => } else if (data.length < 0) {
// @mutant crypto/Cipher.ts :: if (options.iv.length !== blockLength) { => if (options.iv.length < blockLength) {
// @mutant crypto/KeyWrap.ts :: if (length % 8 !== 0 || length < 16 + overhead) { => if (length % 8 !== 0 || length < 16) {
// @mutant crypto/internal/key.ts :: cache.set(key, cryptoKey) => void 0
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Cause from "effect/Cause"
import type * as Context from "effect/Context"
import * as Aead from "effect/crypto/Aead"
import * as Cipher from "effect/crypto/Cipher"
import type * as CryptoError from "effect/crypto/CryptoError"
import * as Digest from "effect/crypto/Digest"
import * as Kdf from "effect/crypto/Kdf"
import * as KeyWrap from "effect/crypto/KeyWrap"
import * as Mac from "effect/crypto/Mac"
import * as SecureRandom from "effect/crypto/SecureRandom"
import * as WebCrypto from "effect/crypto/WebCrypto"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Layer from "effect/Layer"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"
import { check, getProblem } from "./Problems.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws share no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => getProblem()

export const isRight = () => getProblem() === ""

const world = new World()

/** What reaches WebCrypto, which answers with `answer` or fails with an error of that name. */
let calls: Array<{ readonly name: string; readonly params: unknown }> = []
let failure: string | undefined = undefined as string | undefined
let answer = new Uint8Array(0)

const call = (name: string) => async (params: unknown) => {
  calls.push({ name, params })
  if (failure !== undefined) throw Object.assign(new Error("no"), { name: failure })
  return answer.slice().buffer
}

const crypto = {
  getRandomValues: (bytes: Uint8Array) => bytes.fill(3),
  subtle: {
    encrypt: call("encrypt"),
    decrypt: call("decrypt"),
    sign: call("sign"),
    deriveBits: async (params: unknown, _key: unknown, length: number) => {
      calls.push({ name: "deriveBits", params })
      return new ArrayBuffer(length / 8)
    },
    importKey: async (_format: string, _data: unknown, algorithm: unknown) => {
      calls.push({ name: "importKey", params: algorithm })
      return { algorithm, usages: ["encrypt", "decrypt", "wrapKey", "unwrapKey"], extractable: true }
    },
    exportKey: async () => answer.slice().buffer,
    wrapKey: call("wrapKey"),
    unwrapKey: call("unwrapKey")
  }
} as unknown as typeof globalThis.crypto

const services: Context.Context<
  Aead.Aead | Cipher.Cipher | Mac.Mac | Kdf.Kdf | KeyWrap.KeyWrap | SecureRandom.SecureRandom
> = world.sync(
  Layer.buildWithScope(
    Layer.mergeAll(
      Aead.layerWebCrypto,
      Cipher.layerWebCrypto,
      Mac.layerWebCrypto,
      Kdf.layerWebCrypto,
      KeyWrap.layerWebCrypto
    )
      .pipe(Layer.provideMerge(SecureRandom.layerWebCrypto), Layer.provide(WebCrypto.layer(crypto))),
    Scope.makeUnsafe()
  )
)

type Services = typeof services extends Context.Context<infer R> ? R : never

/** The value, or the name of the reason, with the calls to WebCrypto. */
const run = async <A>(effect: Effect.Effect<A, CryptoError.CryptoError, Services>) => {
  calls = []
  const fiber = world.fork(Effect.provideContext(effect, services))
  for (let steps = 0; fiber.pollUnsafe() === undefined && steps < 50; steps++) {
    await undefined
    world.runBatch()
  }
  const exit = fiber.pollUnsafe()
  const made = calls
  calls = []
  if (exit === undefined) return { value: undefined, reason: "never ends", calls: made }
  if (Exit.isSuccess(exit)) return { value: exit.value, reason: undefined, calls: made }
  const error = Cause.squash(exit.cause) as CryptoError.CryptoError
  return { value: undefined, reason: Cause.hasDies(exit.cause) ? "defect" : error.reason._tag, calls: made }
}

const count = (made: typeof calls, name: string) => made.filter((entry) => entry.name === name).length

/** A nonce of the wrong length never reaches WebCrypto, a short text can't be right, and a key is imported once. */
export const callsAead = async (
  nonce: 0 | 11 | 12 | 13,
  length: 0 | 15 | 16 | 17,
  isDecrypting: boolean,
  hasAad: boolean,
  error: "OperationError" | "InvalidAccessError" | "NotSupportedError" | undefined
) => {
  const key = world.sync(Aead.key(Aead.aes256Gcm, new Uint8Array(32)))
  const options = { nonce: new Uint8Array(nonce), ...(hasAad ? { aad: Uint8Array.of(1) } : {}) }
  const use = Effect.flatMap(
    Aead.Aead,
    (aead) =>
      isDecrypting
        ? aead.decrypt(key, new Uint8Array(length), options)
        : aead.encrypt(key, new Uint8Array(length), options)
  )
  answer = Uint8Array.of(7)
  failure = error
  const first = await run(use)
  const second = await run(use)
  failure = undefined
  const isValid = nonce === 12 && (!isDecrypting || length >= 16)
  const expected = nonce !== 12
    ? "InvalidArgument"
    : !isValid
    ? "DecryptionFailed"
    : error === "OperationError"
    ? isDecrypting ? "DecryptionFailed" : "defect"
    : error === "InvalidAccessError"
    ? "InvalidKey"
    : error === "NotSupportedError"
    ? "Unsupported"
    : undefined
  check(first.reason === expected, `${first.reason}, not ${expected}`)
  check(expected !== undefined || String(first.value) === "7", `${first.value}`)
  check(first.calls.length === (isValid ? 2 : 0), `${first.calls.length} calls`)
  check(count(second.calls, "importKey") === 0, "imports the key again")
  if (!isValid) return
  const params = first.calls[1].params as AesGcmParams
  check(params.tagLength === 128 && ("additionalData" in params) === hasAad, JSON.stringify(params))
}

/** A bad length of a CBC text is the same error as bad padding, so nobody can tell them apart. */
export const callsCipher = async (
  iv: 15 | 16 | 17,
  length: 0 | 1 | 15 | 16 | 17 | 32,
  isCbc: boolean,
  isDecrypting: boolean,
  isFailing: boolean
) => {
  const key = world.sync(Cipher.key(isCbc ? Cipher.aes256Cbc : Cipher.aes256Ctr, new Uint8Array(32)))
  answer = Uint8Array.of(7)
  failure = isFailing ? "OperationError" : undefined
  const { calls: made, reason } = await run(
    Effect.flatMap(
      Cipher.Cipher,
      (cipher) => cipher[isDecrypting ? "decrypt" : "encrypt"](key, new Uint8Array(length), { iv: new Uint8Array(iv) })
    )
  )
  failure = undefined
  const isPadded = !isCbc || !isDecrypting || (length > 0 && length % 16 === 0)
  const expected = iv !== 16
    ? "InvalidArgument"
    : !isPadded
    ? "DecryptionFailed"
    : isFailing
    ? isCbc && isDecrypting ? "DecryptionFailed" : "defect"
    : undefined
  check(reason === expected, `${reason}, not ${expected}`)
  check(made.length === (iv === 16 && isPadded ? 2 : 0), `${made.length} calls`)
}

const digests = { sha1: Digest.sha1, sha256: Digest.sha256, md5: Digest.md5 }

/** Lengths and costs that a backend would wrap or crash on never reach it. */
export const callsKdf = async (
  kind: "hkdf" | "pbkdf2" | "argon2id",
  hash: "sha1" | "sha256" | "md5",
  double: -2 | 0 | 1 | 2 | 10200 | 10202 | 16320 | 16322,
  cost: "none" | "one" | "most" | "more",
  hasInfo: boolean
) => {
  const length = double / 2
  const iterations = { none: 0, one: 1, most: 2 ** 31 - 1, more: 2 ** 31 }[cost]
  const algorithm = kind === "hkdf"
    ? Kdf.hkdf(digests[hash])
    : kind === "pbkdf2"
    ? Kdf.pbkdf2({ hash: digests[hash], iterations })
    : Kdf.argon2id()
  const { calls: made, reason, value } = await run(
    Effect.flatMap(Kdf.Kdf, (kdf) =>
      kdf.derive(algorithm, new Uint8Array(1), {
        salt: new Uint8Array(1),
        length,
        ...(hasInfo ? { info: new Uint8Array(1) } : {})
      }))
  )
  const isLength = length >= 1 && Number.isInteger(length) &&
    (kind !== "hkdf" || length <= 255 * digests[hash].outputLength)
  const isRight = isLength && hash !== "md5" &&
    (kind === "hkdf" || (!hasInfo && iterations >= 1 && iterations < 2 ** 31))
  if (kind === "argon2id") {
    check(reason === (hasInfo ? "InvalidArgument" : "Unsupported") && made.length === 0, `${reason}`)
  } else {
    check(
      isRight ? value?.length === length : reason === "InvalidArgument" && made.length === 0,
      `${reason} for ${length}`
    )
  }
}

/** AES-KW takes blocks of 8 bytes, at least two, and one more when they are wrapped. */
export const callsKeyWrap = async (
  length: 0 | 8 | 15 | 16 | 17 | 24 | 32,
  isUnwrapping: boolean,
  isFailing: boolean
) => {
  const wrapKey = world.sync(KeyWrap.key(KeyWrap.aes256Kw, new Uint8Array(32)))
  answer = new Uint8Array(32).fill(7)
  failure = isFailing ? "OperationError" : undefined
  const { reason, value } = await run(
    Effect.flatMap(KeyWrap.KeyWrap, (service): Effect.Effect<object, CryptoError.CryptoError> =>
      isUnwrapping
        ? service.unwrap(wrapKey, Mac.hmacSha256, new Uint8Array(length))
        : Effect.flatMap(Mac.key(Mac.hmacSha256, new Uint8Array(length)), (key) => service.wrap(wrapKey, key)))
  )
  failure = undefined
  const isBlocks = length % 8 === 0 && length >= (isUnwrapping ? 24 : 16)
  const expected = length === 0 && !isUnwrapping
    ? "InvalidKey"
    : !isBlocks
    ? "InvalidArgument"
    : isFailing
    ? isUnwrapping ? "DecryptionFailed" : "defect"
    : undefined
  check(reason === expected, `${reason}, not ${expected}`)
  if (isUnwrapping && value !== undefined) {
    check(world.sync(Mac.toBytes(value as Mac.Key)).every((byte) => byte === 7), "another key")
  }
}
