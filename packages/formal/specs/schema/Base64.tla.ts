// @heap 10000
// @mutant encoding/Base64.ts :: const missingOctets = stripped.endsWith("==") ? 2 => const missingOctets = stripped.endsWith("==") ? 1
// @mutant encoding/Base64Url.ts :: (b << 4) | (c >> 2) => (b << 4) | (c >> 3)
// @mutant encoding/Hex.ts :: digit === -1 ? 255 : digit => digit === -1 ? 15 : digit
import * as Base64 from "effect/encoding/Base64"
import * as Base64Url from "effect/encoding/Base64Url"
import * as Hex from "effect/encoding/Hex"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"

type Byte = 0 | 1 | 63 | 64 | 170 | 251 | 255

const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

/** The digits that `Base64.tla` defines, which it proves to decode to the same bytes. */
const toSextets = (bytes: ReadonlyArray<number>) => {
  let text = ""
  for (let group = 0; group < bytes.length; group += 3) {
    const [a, b = 0, c = 0] = bytes.slice(group, group + 3)
    text += alphabet[Math.floor(a / 4)] + alphabet[(a % 4) * 16 + Math.floor(b / 16)]
    if (group + 1 < bytes.length) text += alphabet[(b % 16) * 4 + Math.floor(c / 64)]
    if (group + 2 < bytes.length) text += alphabet[c % 64]
  }
  return text
}

const equals = (result: Result.Result<Uint8Array, unknown>, bytes: ReadonlyArray<number>) =>
  Result.isSuccess(result) && result.success.length === bytes.length &&
  bytes.every((byte, index) => result.success[index] === byte)

const checkBytes = (bytes: ReadonlyArray<number>) => {
  const input = new Uint8Array(bytes)
  const digits = toSextets(bytes)
  const padded = digits + "=".repeat((4 - digits.length % 4) % 4)
  const urlSafe = (text: string) => text.replaceAll("+", "-").replaceAll("/", "_")
  check(Base64.encode(input) === padded, "Base64.encode gives other digits")
  check(Base64.encodeUnpadded(input) === digits, "Base64.encodeUnpadded gives other digits")
  check(Base64Url.encode(input) === urlSafe(digits), "Base64Url.encode gives other digits")
  check(Base64Url.encodePadded(input) === urlSafe(padded), "Base64Url.encodePadded gives other digits")
  check(equals(Base64.decode(padded), bytes), "Base64.decode gives other bytes")
  check(equals(Base64.decodeLenient(digits), bytes), "decodeLenient fails on unpadded text")
  check(equals(Base64.decodeLenient(urlSafe(digits)), bytes), "decodeLenient fails on the URL alphabet")
  check(equals(Base64Url.decode(urlSafe(digits)), bytes), "Base64Url.decode gives other bytes")
  check(equals(Base64Url.decode(urlSafe(padded)), bytes), "Base64Url.decode fails on padded text")
}

export const roundTrips = (length: 0 | 1 | 2 | 3 | 4, a: Byte, b: Byte, c: Byte) => {
  checkBytes([a, b, c, a].slice(0, length))
}

/** Lengths around 32, 64 and 128 bytes take other paths of the source. */
export const roundTripsLong = (length: 31 | 32 | 33 | 34 | 65 | 126 | 127 | 128 | 129 | 130, first: Byte) => {
  checkBytes(Array.from({ length }, (_, index) => (first + index * 37) % 256))
}

const digits = "0123456789abcdef"

export const hexRoundTrips = (length: 0 | 1 | 2 | 63 | 64 | 65 | 512 | 513, first: Byte, second: Byte) => {
  const bytes = Array.from({ length }, (_, index) => index === 0 ? first : (second + index * 37) % 256)
  const text = bytes.map((byte) => digits[Math.floor(byte / 16)] + digits[byte % 16]).join("")
  check(Hex.encode(new Uint8Array(bytes)) === text, "Hex.encode gives other digits")
  check(equals(Hex.decode(text), bytes), "Hex.decode gives other bytes")
  check(equals(Hex.decode(text.toUpperCase()), bytes), "Hex.decode fails on upper case")
}

type Char = "A" | "/" | "-" | "=" | "!" | "\n" | "é"

/** Accepts exactly whole groups of the alphabet, with at most two `=` at the end. CR and LF are skipped. */
export const rejectsMalformedBase64 = (a: Char, b: Char, c: Char, d: Char) => {
  const text = a + b + c + d
  const stripped = text.replaceAll("\n", "")
  const isValid = stripped.length % 4 === 0 && /^[A-Za-z0-9+/]*={0,2}$/.test(stripped)
  check(Result.isSuccess(Base64.decode(text)) === isValid, "Base64.decode is wrong about what is valid")
}

export const rejectsMalformedHex = (a: "0" | "f" | "F" | "g" | "é" | "", b: "0" | "f" | "F" | "g" | "é" | "") => {
  const isValid = /^([0-9a-fA-F]{2})*$/.test(a + b)
  check(Result.isSuccess(Hex.decode(a + b)) === isValid, "Hex.decode is wrong about what is valid")
}
