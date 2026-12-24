// `HttpClient.retryTransient({ times: 3 })` sends one request and at most 3 retries when the server always answers 503,
// and also when the connection always fails. When both happen, each failed connection starts the count of the answers
// again, so one call sends up to (times + 1)² = 16 requests. The same goes for a schedule such as `Schedule.recurs(3)`.
// The docs don't say what `times` counts, and the tests cover only one kind of failure at a time.

import * as Effect from "effect/Effect"
import * as HttpClient from "effect/http/HttpClient"
import * as HttpClientError from "effect/http/HttpClientError"
import * as HttpClientResponse from "effect/http/HttpClientResponse"

const times = 3

/** The number of requests for one call to a server that is unavailable, or can't be reached, in this order. */
const requests = async (isReached: (attempt: number) => boolean) => {
  let attempts = 0
  const client = HttpClient.make((request) =>
    Effect.suspend(() =>
      isReached(attempts++)
        ? Effect.succeed(HttpClientResponse.fromWeb(request, new Response("", { status: 503 })))
        : Effect.fail(
          new HttpClientError.HttpClientError({ reason: new HttpClientError.TransportError({ request }) })
        )
    )
  ).pipe(HttpClient.retryTransient({ times }))
  await Effect.runPromiseExit(client.get("http://localhost/"))
  return attempts
}

const answers = await requests(() => true)
const failures = await requests(() => false)
const mixed = await requests((attempt) => attempt % (times + 1) !== times)
console.log(`times: ${times}\nonly 503: ${answers} requests\nonly errors: ${failures}\nboth: ${mixed}`)
process.exitCode = mixed <= times + 1 ? 0 : 1
