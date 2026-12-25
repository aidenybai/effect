// @heap 10000
// @mutant rpc/RpcServer.ts :: if (!responded && !isNotification && !acknowledged && exit._tag === "Failure") { => if (false) {
// @mutant rpc/RpcClient.ts :: sendInterrupt(id, Array.from(interruptors), context) => Effect.void
// @mutant rpc/RpcServer.ts :: fiber.interruptUnsafe(requestFiber.id, RpcSchema.ClientAbort.annotation) => fiber.id
import * as Effect from "effect/Effect"
import type * as Fiber from "effect/Fiber"
import * as Rpc from "effect/rpc/Rpc"
import * as RpcClient from "effect/rpc/RpcClient"
import * as RpcGroup from "effect/rpc/RpcGroup"
import type { FromClient, FromServer, RequestId } from "effect/rpc/RpcMessage"
import * as RpcServer from "effect/rpc/RpcServer"
import * as Schema from "effect/Schema"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

type Call = 0 | 1

const world = new World()
const calls = [0, 1] as const
const group = RpcGroup.make(Rpc.make("Double", { payload: { value: Schema.Number }, success: Schema.Number }))
type Double = RpcGroup.Rpcs<typeof group>

let toServer: Array<FromClient<Double>> = []
let toClient: Array<FromServer<Double>> = []
/** The requests that reached the server, and the handlers that ran. */
let received = [false, false]
let started = [0, 0]
let released = [0, 0]
/** The exits that the server sent. */
let exits = [0, 0]
let isInterruptSent = [false, false]
const fibers: Array<Fiber.Fiber<number> | undefined> = [undefined, undefined]

const handlers = world.sync(group.toHandlers({
  Double: ({ value }) =>
    Effect.acquireUseRelease(
      Effect.sync(() => {
        started[value]++
      }),
      // Call 1 only ends when it is interrupted.
      () => value === 0 ? Effect.as(Effect.yieldNow, 2) : Effect.never,
      () =>
        Effect.sync(() => {
          released[value]++
        })
    )
}))

const scope = Scope.makeUnsafe()
const server = world.sync(
  RpcServer.makeNoSerialization(group, {
    disableTracing: true,
    // Call 1 waits until call 0 ends, so an interrupt can come before its handler starts.
    concurrency: 1,
    onFromServer: (response) =>
      Effect.sync(() => {
        if (response._tag === "Exit") exits[Number(response.requestId)]++
        toClient = [...toClient, response]
      })
  }).pipe(Effect.provideContext(handlers), Scope.provide(scope))
)
let nextId = 0
const client = world.sync(
  RpcClient.makeNoSerialization(group, {
    disableTracing: true,
    generateRequestId: () => nextId as RequestId,
    onFromClient: ({ message }) =>
      Effect.sync(() => {
        if (message._tag === "Interrupt") isInterruptSent[Number(message.requestId)] = true
        toServer = [...toServer, message]
      })
  }).pipe(Scope.provide(scope))
)

const isReturned = (call: Call) => fibers[call] !== undefined && fibers[call].pollUnsafe() !== undefined

/** @fair */
export const start = () => {
  const call = fibers[0] === undefined ? 0 : 1
  if (fibers[call] !== undefined) return
  nextId = call
  fibers[call] = world.fork(client.client.Double({ value: call }))
}

/** One of the calls. With both, the check has 6,213 states and also passes. */
export const interrupt = (call: Call) => {
  if (fibers[call] === undefined || isReturned(call) || isInterruptSent.includes(true)) return
  fibers[call].interruptUnsafe()
}

/** @fair */
export const deliverToServer = () => {
  if (toServer.length === 0) return
  const [message, ...rest] = toServer
  toServer = rest
  if (message._tag === "Request") received[Number(message.id)] = true
  world.fork(server.write(0, message))
}

/** @fair */
export const deliverToClient = () => {
  if (toClient.length === 0) return
  const [message, ...rest] = toClient
  toClient = rest
  world.fork(client.write(message))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

const isQuiet = () => toServer.length === 0 && toClient.length === 0 && world.idle

/** A call that isn't interrupted returns the answer to its own request. */
export const returnsItsAnswer = () =>
  calls.every((call) => {
    const exit = fibers[call]?.pollUnsafe()
    return exit === undefined || (exit._tag === "Success" ? call === 0 && exit.value === 2 : isInterruptSent[call])
  })

/** The server runs no handler for a call that its client gave up. */
export const stopsInterruptedHandlers = () =>
  !isQuiet() || calls.every((call) => started[call] === released[call] || !isInterruptSent[call])

/** Even a call that the client gave up gets its exit, unless the handler of call 1 still runs. */
export const answersEveryCall = () =>
  !isQuiet() || calls.every((call) => !received[call] || exits[call] > 0 || (call === 1 && !isInterruptSent[call]))

export const runsOnce = () => started.every((count) => count <= 1) && exits.every((count) => count <= 2)

/** @eventually */
export const callEnds = () => isReturned(0)

const getClient = (call: Call) => {
  if (fibers[call] === undefined) return "idle"
  if (isInterruptSent[call]) return "interrupted"
  return isReturned(call) ? "returned" : "waiting"
}

/** Call 1 never ends by itself, so this leaves out the fairness of `FairSpec`.
 *
 * @refines ./RpcSession.tla Spec
 */
export const refinesRpcSession = () => ({
  client: new Map(calls.map((call) => [call, getClient(call)])),
  server: new Map(calls.map((call) => [call, exits[call] > 0 ? "done" : received[call] ? "running" : "idle"])),
  up: new Map(calls.map((call) => [
    call,
    toServer.flatMap((message) =>
      "requestId" in message && message.requestId === call
        ? [message._tag]
        : "id" in message && message.id === call
        ? [message._tag]
        : []
    )
  ])),
  down: new Map(calls.map((call) => [
    call,
    toClient.filter((message) => message._tag === "Exit" && message.requestId === call).length
  ]))
})
