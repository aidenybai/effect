// @heap 10000
// @mutant http/HttpClient.ts :: if (Cause.hasInterrupts(cause)) { => if (Cause.hasDies(cause)) {
// @mutant http/HttpClient.ts :: scope !== undefined, => scope === undefined,
// @mutant http/HttpClient.ts :: response.status === 503 || => response.status === 200 ||
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Headers from "effect/http/Headers"
import * as HttpClient from "effect/http/HttpClient"
import * as HttpClientError from "effect/http/HttpClientError"
import type { HttpClientResponse } from "effect/http/HttpClientResponse"
import * as References from "effect/References"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

type Answer = "ok" | "unavailable" | "unreachable"

const times = 1
const world = new World()

/** One entry for each request that the transport got. */
const attempts: Array<{ readonly signal: AbortSignal; answer: Answer | "open" | "stopped" }> = []
let respond: ((answer: Answer) => void) | undefined = undefined
let call: Fiber.Fiber<HttpClientResponse, HttpClientError.HttpClientError> | undefined = undefined
let reader: Fiber.Fiber<string, HttpClientError.HttpClientError> | undefined = undefined
let isScoped = false
let isInterrupted = false
let isReaderStopped = false
let isScopeClosed = false
let isOverlapping = false
const scope = Scope.makeUnsafe()

const client = HttpClient.make((request, _url, signal) =>
  Effect.suspend(() => {
    if (attempts.some(({ answer }) => answer === "open")) isOverlapping = true
    const attempt: (typeof attempts)[number] = { signal, answer: "open" }
    attempts.push(attempt)
    return Effect.onInterrupt(
      Effect.callback<HttpClientResponse, HttpClientError.HttpClientError>((resume) => {
        respond = (answer) => {
          attempt.answer = answer
          resume(Effect.flatMap(Effect.yieldNow, () =>
            answer === "unreachable"
              ? Effect.fail(
                new HttpClientError.HttpClientError({ reason: new HttpClientError.TransportError({ request }) })
              )
              : Effect.succeed({
                request,
                status: answer === "ok" ? 200 : 503,
                headers: Headers.empty,
                text: Effect.never
              } as unknown as HttpClientResponse)))
        }
      }),
      () =>
        Effect.sync(() => {
          if (attempt.answer === "open") attempt.answer = "stopped"
          respond = undefined
        })
    )
  })
).pipe(HttpClient.retryTransient({ times }))

export const start = (scoped: boolean) => {
  if (call !== undefined) return
  isScoped = scoped
  const get = scoped
    ? HttpClient.withScope(client).get("http://localhost/").pipe(Scope.provide(scope))
    : client.get("http://localhost/")
  call = world.fork(Effect.provideService(get, References.TracerEnabled, false))
}

export const answer = (kind: Answer) => {
  if (respond === undefined) return
  const run = respond
  respond = undefined
  run(kind)
}

export const interrupt = () => {
  if (call === undefined || isInterrupted || call.pollUnsafe() !== undefined) return
  isInterrupted = true
  world.sync(Effect.sync(() => call?.interruptUnsafe()))
}

const response = () => {
  const exit = call?.pollUnsafe()
  return exit !== undefined && Exit.isSuccess(exit) ? exit.value : undefined
}

/** Reads the body, which never ends here. */
export const read = () => {
  const value = response()
  if (value === undefined || reader !== undefined) return
  reader = world.fork(value.text)
}

export const stopReading = () => {
  if (reader === undefined || isReaderStopped) return
  isReaderStopped = true
  world.sync(Effect.sync(() => reader?.interruptUnsafe()))
}

export const closeScope = () => {
  if (!isScoped || isScopeClosed) return
  isScopeClosed = true
  world.fork(Scope.close(scope, Exit.void))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

const count = (kind: Answer) => attempts.filter(({ answer }) => answer === kind).length

/** The next request only starts after the answer to the last one. */
export const oneAtATime = () => !isOverlapping

/**
 * No request comes after an answer that is good, and `times` bounds the retries for answers and for errors. Both
 * together can be more: repros/undecided/services-retry-transient-times.ts
 */
export const boundsRetries = () =>
  attempts.slice(0, -1).every(({ answer }) => answer === "unavailable" || answer === "unreachable") &&
  count("unreachable") <= times + 1 &&
  (count("unreachable") > 0 || count("unavailable") <= times + 1)

/** The caller gets what the last request got. */
export const returnsLast = () => {
  const exit = call?.pollUnsafe()
  if (exit === undefined || isInterrupted) return true
  const last = attempts[attempts.length - 1].answer
  return Exit.isSuccess(exit) ? exit.value.status === (last === "ok" ? 200 : 503) : last === "unreachable"
}

/** A request that is interrupted is aborted. */
export const abortsInterrupted = () =>
  !world.idle || attempts.every(({ answer, signal }) => answer !== "stopped" || signal.aborted)

/** Without a scope the answer stays usable until a reader of its body is interrupted. */
export const keepsAnswer = () => {
  if (isScoped || isInterrupted || response() === undefined || !world.idle) return true
  return attempts[attempts.length - 1].signal.aborted === isReaderStopped
}

/** A scope aborts every request of the call when it closes, and only an interrupt does so before. */
export const scopeAborts = () =>
  !isScoped || !world.idle ||
  attempts.every(({ signal }) => signal.aborted ? isScopeClosed || isInterrupted : !isScopeClosed)

const isDone = () => call?.pollUnsafe() !== undefined

/** @leadsTo isDone */
export const isStopping = () => isInterrupted

export const waitsForAnswer = () => call === undefined || !world.idle || isDone() || respond !== undefined
