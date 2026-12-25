// @mutant ai/WorkloadIdentity.ts :: request.headers.authorization === `Bearer ${Redacted.value(token.value)}` => token !== undefined
// @mutant ai/WorkloadIdentity.ts :: response.status === 401 ? invalidate(response.request) : Effect.void => Effect.void
// @mutant ai/WorkloadIdentity.ts :: Math.max(exit.value.expiresIn - 30, exit.value.expiresIn * 0.75) => exit.value.expiresIn + 1
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as WorkloadIdentity from "effect/ai/WorkloadIdentity"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Headers from "effect/http/Headers"
import * as HttpClient from "effect/http/HttpClient"
import type * as HttpClientError from "effect/http/HttpClientError"
import * as HttpClientRequest from "effect/http/HttpClientRequest"
import type { HttpClientResponse } from "effect/http/HttpClientResponse"
import * as Redacted from "effect/Redacted"
import * as References from "effect/References"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

const maxTokens = 2
const maxCalls = 4
const lifetime = 100_000
/** The docs promise three quarters of it here, which is more than all but 30 seconds. */
const usable = 75_000

const world = new World()

/** The time at which each token was given out, from the first one on. */
let minted: ReadonlyArray<number> = []
let settleExchange: ((isGiven: boolean) => void) | undefined
let isExchangedTogether = false
/** The one thing that goes wrong. */
let trouble: "none" | "failure" | "revoked" | "expired" | "interrupt" = "none"
/** The oldest token that the API still takes. */
let oldest = 1
let isStale = false
/** The answers of the API that didn't arrive yet, by caller. */
const replies: Array<(() => void) | undefined> = [undefined, undefined]
/** The tokens that were refused, and those that were when each caller began. */
let refused: ReadonlyArray<number> = []
const known: Array<ReadonlyArray<number>> = [[], []]
let hasResent = false

const respond = (request: HttpClientRequest.HttpClientRequest, status: number, body = "") =>
  ({
    request,
    status,
    headers: Headers.empty,
    stream: Stream.make(new TextEncoder().encode(body))
  }) as unknown as HttpClientResponse

const tokenClient = HttpClient.make((request) =>
  Effect.callback<HttpClientResponse>((resume) => {
    if (settleExchange !== undefined) isExchangedTogether = true
    settleExchange = (isGiven) => {
      settleExchange = undefined
      if (isGiven) minted = [...minted, world.now]
      const body = JSON.stringify({ access_token: `t${minted.length}`, expires_in: lifetime / 1000 })
      resume(Effect.succeed(isGiven ? respond(request, 200, body) : respond(request, 500)))
    }
    return Effect.sync(() => {
      settleExchange = undefined
    })
  })
)

const api = HttpClient.make((request) =>
  Effect.callback<HttpClientResponse>((resume) => {
    const token = Number(/^Bearer t(\d+)$/.exec(request.headers.authorization ?? "")?.[1])
    const caller = request.url.endsWith("0") ? 0 : 1
    if (!(world.now < minted[token - 1] + usable)) isStale = true
    if (known[caller].includes(token)) hasResent = true
    replies[caller] = () => {
      const isGood = token >= oldest
      replies[caller] = undefined
      if (!isGood) refused = refused.concat(token)
      resume(Effect.succeed(respond(request, isGood ? 200 : 401)))
    }
    return Effect.sync(() => {
      replies[caller] = undefined
    })
  })
)

const transform = world.sync(
  WorkloadIdentity.make({
    tokenUrl: "https://auth.test/token",
    identityToken: Effect.succeed(Redacted.make("identity")),
    exchangeRequest: (request, token) => HttpClientRequest.bodyText(request, token)
  }).pipe(Effect.provideService(HttpClient.HttpClient, tokenClient))
)

const client = transform(api)

const callers: Array<Fiber.Fiber<void, HttpClientError.HttpClientError> | undefined> = [
  undefined,
  undefined
]
let calls = 0

/** The tasks of an event have one order, and run in its step. */
const runAll = () => {
  while (world.runTask(0)) {
    // Runs until nothing is left.
  }
}

/** At most four requests, by two callers. */
export const send = (caller: 0 | 1) => {
  if (calls === maxCalls || (callers[caller] !== undefined && callers[caller].pollUnsafe() === undefined)) return
  calls++
  known[caller] = refused
  callers[caller] = world.fork(
    client.get(`https://api.test/${caller}`).pipe(
      Effect.asVoid,
      Effect.provideService(References.TracerEnabled, false)
    )
  )
  runAll()
}

/** The API answers. @fair */
export const reply = (caller: 0 | 1) => {
  replies[caller]?.()
  runAll()
}

/** @fair */
export const give = () => {
  if (minted.length < maxTokens) settleExchange?.(true)
  runAll()
}

export const refuse = () => {
  if (trouble !== "none" || settleExchange === undefined) return
  trouble = "failure"
  settleExchange(false)
  runAll()
}

/** The API stops taking the tokens so far. */
export const revoke = () => {
  if (trouble !== "none" || minted.length === 0) return
  trouble = "revoked"
  oldest = minted.length + 1
}

/** Time passes until the token is no longer used, though it is still valid. */
export const wait = () => {
  if (trouble !== "none" || minted.length === 0) return
  trouble = "expired"
  world.now += usable
}

export const leave = () => {
  if (trouble !== "none" || callers[0] === undefined || callers[0].pollUnsafe() !== undefined) return
  trouble = "interrupt"
  callers[0].interruptUnsafe()
  runAll()
}

/** Callers that need a token at the same time share one exchange. */
export const exchangesOnce = () => !isExchangedTogether

/** A caller that begins after a token was refused gets another one. */
export const replacesRefused = () => !hasResent

/** A token is never sent after its time. */
export const sendsValidTokens = () => !isStale

/** Only a revocation or an expiry takes a second exchange: a good token isn't thrown away. */
export const keepsTokens = () => minted.length + (settleExchange === undefined ? 0 : 1) <= maxExchanges()
const maxExchanges = () => trouble === "revoked" || trouble === "expired" ? 2 : 1

const isAnswered = () => callers.every((fiber) => fiber === undefined || fiber.pollUnsafe() !== undefined)

/** @leadsTo isAnswered */
export const isAsking = () => !isAnswered()
