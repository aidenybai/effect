// @heap 4000
// @timeout 600
// @mutant jose/Jwks.ts :: if (pending !== undefined) return restore(Deferred.await(pending)) => if (pending !== undefined) return Effect.succeed(undefined)
// @mutant jose/Jwks.ts :: lastFailed = Exit.isFailure(exit) => lastFailed = false
// @mutant jose/Jwks.ts :: if (current !== undefined && current.expiresAt > now) { => if (current !== undefined) {
// @mutant jose/Jwks.ts :: now - lastAttempt < cooldown => now < lastAttempt
import * as Cause from "effect/Cause"
import * as WebCrypto from "effect/crypto/WebCrypto"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Fiber from "effect/Fiber"
import * as HttpClient from "effect/http/HttpClient"
import type { HttpClientResponse } from "effect/http/HttpClientResponse"
import type * as JoseError from "effect/jose/JoseError"
import type * as Jwk from "effect/jose/Jwk"
import * as Jwks from "effect/jose/Jwks"
import * as References from "effect/References"
import * as Scope from "effect/Scope"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { Url } from "./WebGlobals.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

class IssuerUrl extends Url {
  readonly username = ""
  readonly password = ""
}
Object.assign(globalThis, { URL: IssuerUrl })

type Kid = "a" | "b"
type Caller = 0 | 1
type Answer = "none" | "waiting" | "found" | "missing" | "unavailable"

const url = "https://issuer.test/keys"
const timeToLive = 2
const cooldown = 1
const timeout = 2
const limit = 2

const world = new World()
const scope = Scope.makeUnsafe()
/** Ends the request that is in flight. */
let respond: ((kid: Kid | undefined) => void) | undefined = undefined as ((kid: Kid | undefined) => void) | undefined
let hasOverlap = false
let isClosed = false

const encoder = new TextEncoder()
const client = HttpClient.make((request) =>
  Effect.onExit(
    Effect.callback<HttpClientResponse>((resume) => {
      if (respond !== undefined) hasOverlap = true
      respond = (kid) => {
        const keys = [{ kty: "OKP", crv: "Ed25519", x: "", kid }]
        resume(Effect.succeed({
          request,
          url,
          status: kid === undefined ? 500 : 200,
          stream: Stream.succeed(encoder.encode(JSON.stringify({ keys })))
        } as unknown as HttpClientResponse))
      }
    }),
    () =>
      Effect.sync(() => {
        respond = undefined
      })
  )
)

/** Without WebCrypto, a caller dies as soon as it has found its key and imports it, instead of waiting for a promise. */
const crypto = {} as typeof globalThis.crypto

const jwks = world.sync(
  // Every request has a buffer of the maximal size, which would fill the states.
  Jwks.makeRemote({ url, timeToLive, cooldown, timeout, maxResponseBytes: 128 }).pipe(
    Effect.provideService(HttpClient.HttpClient, client),
    Scope.provide(scope)
  )
)

let keys: ReadonlyArray<Kid> = []
let until = 0
let lastAttempt = -cooldown
let hasFailed = false
let asked = 0
const wanted: readonly [Kid, Kid] = ["a", "b"]
const answers: [Answer, Answer] = ["none", "none"]
type Call = Fiber.Fiber<Jwk.VerificationKey, JoseError.JoseError> | undefined
const calls: [Call, Call] = [undefined, undefined]

const settle = () => {
  while (world.runBatch()) {
    // Everything but the request takes no time.
  }
  for (const caller of [0, 1] as const) {
    const exit = calls[caller]?.pollUnsafe()
    if (exit === undefined) continue
    calls[caller] = undefined
    if (Exit.isSuccess(exit)) {
      answers[caller] = "none"
      continue
    }
    const error = Cause.squash(exit.cause) as Error & Partial<JoseError.JoseError>
    answers[caller] = error.reason === undefined
      ? error.message.includes("subtle") ? "found" : "none"
      : error.reason._tag === "KeyNotFound"
      ? "missing"
      : error.reason._tag === "KeySetUnavailable"
      ? "unavailable"
      : "none"
  }
}

/** Caller 0 wants key a and caller 1 wants key b. */
export const ask = (caller: Caller) => {
  if (calls[caller] !== undefined || asked === 2) return
  asked++
  const wasFetching = respond !== undefined
  answers[caller] = "waiting"
  calls[caller] = world.fork(
    jwks.resolve({ algorithm: "EdDSA", kid: wanted[caller] }).pipe(
      Effect.provideService(WebCrypto.WebCrypto, crypto),
      Effect.provideService(References.TracerEnabled, false)
    )
  )
  settle()
  if (!wasFetching && respond !== undefined) lastAttempt = world.now
}

/** The issuer has key a at first, and key b instead from the second response on. */
export const succeed = () => {
  if (respond === undefined) return
  const kid = keys.length === 0 ? "a" : "b"
  keys = [kid]
  until = world.now + timeToLive
  hasFailed = false
  respond(kid)
  settle()
}

export const fail = () => {
  if (respond === undefined) return
  hasFailed = true
  respond(undefined)
  settle()
}

/** The request goes on without the caller. Either caller can be the one that starts it, so one interrupt is enough. */
export const interrupt = (caller: 0) => {
  const call = calls[caller]
  if (call === undefined || answers[caller] !== "waiting") return
  calls[caller] = undefined
  answers[caller] = "none"
  world.fork(Fiber.interrupt(call))
  settle()
}

const isLate = () => world.timers.length > 0 && world.timers[0].at <= world.now

/** The request takes too long. @fair */
export const expire = () => {
  if (!isLate()) return
  hasFailed = true
  world.runTimer()
  settle()
}

/** @fair */
export const tick = () => {
  if (!isLate() && !isClosed && world.now < limit) world.now++
}

export const close = () => {
  if (isClosed) return
  isClosed = true
  world.fork(Scope.close(scope, Exit.void))
  settle()
}

/** A request that would time out after the last tick may go on for ever here. */
const isOver = (caller: Caller) =>
  calls[caller] === undefined || (respond !== undefined && lastAttempt + timeout > limit)

const isFirstOver = () => isOver(0)

const isSecondOver = () => isOver(1)

/** @leadsTo isFirstOver */
export const isFirstAsked = () => !isFirstOver()

/** @leadsTo isSecondOver */
export const isSecondAsked = () => !isSecondOver()

export const oneAtATime = () => !hasOverlap

/** @refines ./JwksRemoteTimes.tla */
export const spec = () => ({
  now: world.now,
  keys: new Set(keys),
  until,
  isFetching: respond !== undefined,
  lastAttempt,
  hasFailed,
  isClosed,
  wanted: [...wanted],
  answer: [...answers]
})
