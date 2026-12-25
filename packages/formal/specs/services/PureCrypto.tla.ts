// @timeout 600
// @mutant crypto/internal/md5.ts :: if (padOffset > blockLen - pos) { => if (padOffset > blockLen - pos + 1) {
// @mutant crypto/internal/md5.ts :: this.length += data.length => this.length = blockLen
// @mutant crypto/internal/chacha.ts :: if (!equalBytes(passedTag, tag)) { => if (passedTag[0] !== tag[0]) {
import * as Aead from "effect/crypto/Aead"
import { md5 as md5Algorithm } from "effect/crypto/Digest"
import { check } from "../../src/World.ts"

/** The implementations that need no WebCrypto. */
const md5 = md5Algorithm.implementation!
const algorithms = { chacha: Aead.chacha20Poly1305, xchacha: Aead.xchacha20Poly1305 }

const toHex = (bytes: Uint8Array) => Array.from(bytes, (byte) => byte.toString(16).padStart(2, "0")).join("")
const makeText = (length: number) => Uint8Array.from({ length }, (_, i) => i * 7 % 256)

/** What OpenSSL answers. */
const digests = {
  0: "d41d8cd98f00b204e9800998ecf8427e",
  1: "93b885adfe0da089cdf634904fd59f71",
  55: "8d24280288a696559fd8d5aa1b6d8c6e",
  56: "ef2c72b7254c92459e498eddd4ace573",
  63: "c4c8c6d513f4e1604eb18508a1769364",
  64: "a2fcb39a253b9b785b1f97518fa37683",
  65: "e49fe82d0bb12967a196c85de313e446",
  119: "1640deea49ebb258ec6ede18d4b2d2d7",
  120: "05f879f7b542a7ebf0605adff67d4423",
  128: "fe942895e9aae953f3e246e5fd00739d"
}

/** MD5 at every length where its padding changes, also for a view into a larger buffer. */
export const digestsText = (length: keyof typeof digests, isView: boolean) => {
  const text = makeText(length)
  const padded = new Uint8Array(length + 5)
  padded.set(text, 3)
  const result = toHex(md5(isView ? padded.subarray(3, 3 + length) : text))
  check(result === digests[length], `${length} bytes: ${result}`)
}

const key = Uint8Array.from({ length: 32 }, (_, i) => 128 + i)
const nonces = {
  chacha: Uint8Array.of(7, 0, 0, 0, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47),
  xchacha: Uint8Array.from({ length: 24 }, (_, i) => 0x40 + i)
}

/** The MD5 of the text and the tag that OpenSSL answers, without and with 12 bytes of additional data. */
const sealed = {
  0: ["62e6581c17c9518d6afad0fd93a10e09", "130acf1030cc513e5070611ab3acf188"],
  1: ["d0af553759e8b3245774d44fa610a95a", "ccbaa1db97c178166130edb48766cb0f"],
  15: ["a6532244a91d853980476a31fcf28a61", "8a92562851ddfbe8a6b494e03701fc71"],
  16: ["bdb3a7657c5f05cb431a2b07ae3feeb7", "e0ab24dbe7260cd426a4e7080fca66f7"],
  17: ["1e91ec87dee3d09049225943cac542e9", "545e8d46179abe301616ee36945b47cc"],
  63: ["e6abba849bd8e18334ae06ef10e4097d", "b016c5f47f89c0bc91ed4d64788742af"],
  64: ["6c7067a01a82585073c3d81800b0e518", "29ea5f0c2c3c7beebf2a6a825ffa8a5b"],
  65: ["b10db3d465f1c0ec57d867d540a1f599", "a2a5fc71d13f2e17304cfb12d934acc0"],
  129: ["ae86029251f8d03737c52c53f1d89b2d", "dcb7f4c1bf789de9207ef3723fa6121a"]
} as const

/** ChaCha20-Poly1305 is that of OpenSSL, and both ciphers read only what they wrote. */
export const seals = (
  kind: keyof typeof algorithms,
  length: keyof typeof sealed,
  hasAad: boolean,
  change: "nothing" | "first" | "last" | "aad" | "nonce" | "key" | "cut"
) => {
  const aad = hasAad ? Uint8Array.from({ length: 12 }, (_, i) => i) : new Uint8Array(0)
  const text = makeText(length)
  const data = algorithms[kind].implementation!.encrypt(key, nonces[kind], text, aad)
  check(data.length === length + 16, `${data.length} bytes`)
  if (kind === "chacha") {
    check(toHex(md5(data)) === sealed[length][hasAad ? 1 : 0], `${length} bytes: ${toHex(md5(data))}`)
  }
  const flip = (bytes: Uint8Array, index: number) => bytes.map((byte, i) => i === index ? byte ^ 1 : byte)
  const input = change === "first"
    ? flip(data, 0)
    : change === "last"
    ? flip(data, data.length - 1)
    : change === "cut"
    ? data.slice(0, -1)
    : data
  let result: Uint8Array | undefined = undefined as Uint8Array | undefined
  try {
    result = algorithms[kind].implementation!.decrypt(
      change === "key" ? flip(key, 31) : key,
      change === "nonce" ? flip(nonces[kind], 0) : nonces[kind],
      input,
      change === "aad" ? Uint8Array.of(9) : aad
    )
  } catch (error) {
    // Aead.ts refuses a text without a whole tag before it comes here.
    check(length === 0 && change === "cut", `${error}`)
  }
  check(change === "nothing" ? String(result) === String(text) : result === undefined, `${change}: ${result}`)
}

/** The declared sizes are the real ones. */
export const hasSizes = (kind: keyof typeof algorithms) => {
  const algorithm = algorithms[kind]
  check(algorithm.nonceLength === nonces[kind].length && algorithm.keyLength === key.length, algorithm.name)
}

/** The laws have no state. @view */
export const view = () => 0
