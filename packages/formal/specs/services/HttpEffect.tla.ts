// @heap 10000
// @mutant http/HttpEffect.ts :: if (handledSymbol in frame.request) return Effect.failCause(cause) => if (frame.finished) return Effect.failCause(cause)
// @mutant http/HttpEffect.ts :: return finishAfter(this, fiber, sent) => return sent
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Headers from "effect/http/Headers"
import * as HttpEffect from "effect/http/HttpEffect"
import * as HttpServerRequest from "effect/http/HttpServerRequest"
import * as HttpServerResponse from "effect/http/HttpServerResponse"
import * as References from "effect/References"
import { World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

type App = "answers" | "fails" | "dies"
type Hook = "none" | "changes" | "fails"
type Middleware = "none" | "identity" | "refuses"

/** One request of an HTTP server: it is answered once, and its scope closes once after that. */
const world = new World()
const sent: Array<number> = []
let hooks = 0
let opened = 0
let closed = 0
let isClosedEarly = false
let isWriting = false
let isInterrupted = false
let fiber: Fiber.Fiber<void> | undefined = undefined
let expected = 0

const statusOf = (app: App, hook: Hook, middleware: Middleware) =>
  hook === "fails" ? 500 : hook === "changes" ? 201 : middleware === "refuses" ? 429 : app === "answers" ? 200 : 500

export const request = (app: App, hook: Hook, middleware: Middleware, isSlow: boolean, isLost: boolean) => {
  if (fiber !== undefined) return
  // A hook that fails without a middleware sends no answer: repros/bugs/services-pre-response-hook-hangs.ts
  if (hook === "fails" && middleware === "none") return
  expected = statusOf(app, hook, middleware)
  const addHook = hook === "none"
    ? Effect.void
    : HttpEffect.appendPreResponseHandler(() =>
      Effect.suspend(() => {
        hooks++
        return hook === "fails" ? Effect.die("hook") : Effect.succeed(HttpServerResponse.empty({ status: 201 }))
      })
    )
  const answer = app === "answers"
    ? Effect.succeed(HttpServerResponse.empty({ status: 200 }))
    : app === "fails"
    ? Effect.fail("app")
    : Effect.die("app")
  const self = Effect.gen(function*() {
    opened++
    yield* Effect.addFinalizer(() =>
      Effect.sync(() => {
        closed++
        if (sent.length === 0 || isWriting) isClosedEarly = true
      })
    )
    yield* addHook
    if (isSlow) yield* Effect.interruptible(Effect.yieldNow)
    return yield* answer
  })
  const handled = HttpEffect.toHandled(
    self,
    (_, response) =>
      Effect.gen(function*() {
        sent.push(response.status)
        isWriting = true
        yield* Effect.yieldNow
        isWriting = false
        // The connection is gone, so the answer can't be sent again
        if (isLost) return yield* Effect.fail("lost")
      }),
    middleware === "none"
      ? undefined
      : middleware === "identity"
      ? (self) => self
      : () => Effect.as(addHook, HttpServerResponse.empty({ status: 429 }))
  )
  fiber = world.fork(handled.pipe(
    Effect.provideService(
      HttpServerRequest.HttpServerRequest,
      {
        method: "GET",
        url: "/",
        originalUrl: "/",
        headers: Headers.empty
      } as unknown as HttpServerRequest.HttpServerRequest
    ),
    Effect.provideService(References.TracerEnabled, false)
  ))
}

/** The client goes away. */
export const interrupt = () => {
  if (fiber === undefined || isInterrupted) return
  isInterrupted = true
  world.sync(Effect.sync(() => fiber?.interruptUnsafe()))
}

/** @fair */
export const run = (index: 0 | 1) => {
  world.runTask(index)
}

export const answersOnce = () => sent.length <= 1

export const answersRight = () => sent.length === 0 || sent[0] === expected || isInterrupted

export const runsHookOnce = () => hooks <= 1

export const closesAfterAnswer = () => closed <= opened && !isClosedEarly

const isDone = () => fiber?.pollUnsafe() !== undefined && sent.length === 1 && closed === opened

/** @leadsTo isDone */
export const isRequested = () => fiber !== undefined

export const endsWhenIdle = () => fiber === undefined || !world.idle || isDone()
