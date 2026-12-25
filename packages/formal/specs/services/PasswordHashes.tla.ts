// @timeout 600
// @mutant crypto/Password.ts :: Base64.encodeUnpadded(bytes.success) === input => input !== ""
// @mutant crypto/Password.ts :: hash.length !== hashLength => hash.length < 0
import * as Cause from "effect/Cause"
import * as Digest from "effect/crypto/Digest"
import * as Kdf from "effect/crypto/Kdf"
import * as Password from "effect/crypto/Password"
import * as SecureRandom from "effect/crypto/SecureRandom"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Redacted from "effect/Redacted"
import { World } from "../../src/World.ts"
import { check, getProblem } from "./Problems.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws share no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => getProblem()

export const isRight = () => getProblem() === ""

const world = new World()

/** A key derivation that depends on all that it is given. */
const kdf = Kdf.Kdf.of({
  derive: (algorithm, secret, { length, salt }) =>
    Effect.sync(() => {
      const cost = algorithm._tag === "Argon2id"
        ? algorithm.memory + algorithm.passes * 5
        : algorithm._tag === "Pbkdf2"
        ? algorithm.iterations
        : 0
      let sum = [...secret, ...salt].reduce(
        (left, byte) => (left * 31 + byte + 1) % 65_521,
        cost + algorithm.name.length
      )
      return Uint8Array.from({ length }, () => (sum = (sum * 17 + 5) % 65_521) % 256)
    })
})

const passwords = (algorithm: Password.Algorithm) =>
  world.sync(
    Password.Password.pipe(
      Effect.provide(Password.layer({ algorithm })),
      Effect.provideService(Kdf.Kdf, kdf),
      Effect.provideService(SecureRandom.SecureRandom, SecureRandom.make((size) => new Uint8Array(size).fill(251)))
    )
  )

const costs = {
  argon: Kdf.argon2id({ memory: 8, passes: 1, parallelism: 1 }),
  argonMore: Kdf.argon2id({ memory: 8, passes: 2, parallelism: 1 }),
  sha256: Kdf.pbkdf2({ hash: Digest.sha256, iterations: 1 }),
  sha256More: Kdf.pbkdf2({ hash: Digest.sha256, iterations: 10 }),
  sha512: Kdf.pbkdf2({ hash: Digest.sha512, iterations: 1 })
}

type Cost = keyof typeof costs

/** A stored password verifies under any current cost, and needs a new hash only if the cost changed. */
export const storesPasswords = (
  stored: Cost,
  current: Cost,
  password: "" | "a" | "\u00e9$",
  other: "" | "a" | "b",
  isRedacted: boolean
) => {
  const hash = world.sync(passwords(costs[stored]).hash(isRedacted ? Redacted.make(password) : password))
  const service = passwords(costs[current])
  check(world.sync(service.verify(password, hash)), `${hash} refuses its password`)
  check(world.sync(service.verify(other, hash)) === (password === other), `${hash} takes ${other}`)
  check(world.sync(service.needsRehash(hash)) === (stored !== current), `rehash ${stored} for ${current}`)
  check(Password.encode(world.sync(Password.decode(hash))) === hash, "another text")
}

const salt = "AAAAAAAAAAAAAAAAAAAAAA"
const hash32 = `${"A".repeat(42)}A`

/** Only the one text that `encode` writes for a hash is read, apart from the optional length. */
export const readsHashes = (
  start:
    | "$argon2id$v=19$m=8,t=1,p=1"
    | "$argon2id$v=16$m=8,t=1,p=1"
    | "$argon2i$v=19$m=8,t=1,p=1"
    | "$argon2id$v=19$m=08,t=1,p=1"
    | "$argon2id$v=19$t=1,m=8,p=1"
    | "$pbkdf2-sha256$i=1,l=32"
    | "$pbkdf2-sha256$i=1,l=31"
    | "$pbkdf2-sha256$i=1"
    | "$pbkdf2-md5$i=1"
    | "$pbkdf2-sha256$i=9007199254740993",
  end: "right" | "padding" | "bits" | "short" | "salt" | "more"
) => {
  const text = {
    right: `${start}$${salt}$${hash32}`,
    padding: `${start}$${salt}==$${hash32}`,
    bits: `${start}$${salt.slice(0, -1)}B$${hash32}`,
    short: `${start}$${salt}$${hash32.slice(0, -2)}A`,
    salt: `${start}$$${hash32}`,
    more: `${start}$${salt}$${hash32}$`
  }[end]
  const exit = world.syncExit(Password.decode(text))
  const isStart = start === "$argon2id$v=19$m=8,t=1,p=1" || start === "$pbkdf2-sha256$i=1,l=32" ||
    start === "$pbkdf2-sha256$i=1" ||
    (start === "$pbkdf2-sha256$i=1,l=31" && end === "short")
  const isEnd = end === "right" || (end === "short" && start !== "$pbkdf2-sha256$i=1,l=32")
  check(Exit.isSuccess(exit) === (isStart && isEnd), text)
  if (Exit.isFailure(exit)) {
    check(!Cause.hasDies(exit.cause), `${exit.cause}`)
    return
  }
  check(
    Password.encode(exit.value) === text || start === "$pbkdf2-sha256$i=1",
    `${text} becomes ${Password.encode(exit.value)}`
  )
  const service = passwords(costs[start.startsWith("$argon") ? "argon" : "sha256"])
  check(world.sync(service.needsRehash(text)) === (end === "short"), `rehash ${text}`)
}
