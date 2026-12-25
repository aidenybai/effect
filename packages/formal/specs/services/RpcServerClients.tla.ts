// @heap 10000
// @mutant rpc/RpcServer.ts :: if (isShutdown && clients.size === 0) { => if (false) {
// @mutant rpc/RpcServer.ts :: if (client.fibers.size > 0) return Effect.void => if (client.fibers.size > 9) return Effect.void
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Rpc from "effect/rpc/Rpc"
import * as RpcGroup from "effect/rpc/RpcGroup"
import type { RequestId } from "effect/rpc/RpcMessage"
import * as RpcServer from "effect/rpc/RpcServer"
import * as Schema from "effect/Schema"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

type Client = 0 | 1

const world = new World()
const clients = [0, 1] as const
const group = RpcGroup.make(Rpc.make("Wait", { payload: { client: Schema.Number } }))

/** What each client did, and what the server did for it. */
const state = clients.map(() => ({
  isRequested: false,
  isLeft: false,
  isEof: false,
  running: 0,
  exits: 0,
  ends: 0,
  isExitLate: false
}))
/** Ends the handler of a client. */
const answer: Array<(() => void) | undefined> = [undefined, undefined]
let closing: Fiber.Fiber<void> | undefined

const handlers = world.sync(group.toHandlers({
  Wait: ({ client }) =>
    Effect.acquireUseRelease(
      Effect.sync(() => {
        state[client].running++
      }),
      () =>
        Effect.callback<void>((resume) => {
          answer[client] = () => resume(Effect.yieldNow)
        }),
      () => {
        answer[client] = undefined
        const release = Effect.sync(() => {
          state[client].running--
        })
        return client === 0 ? release : Effect.andThen(Effect.yieldNow, release)
      }
    )
}))

const scope = Scope.makeUnsafe()
const server = world.sync(
  RpcServer.makeNoSerialization(group, {
    disableTracing: true,
    onFromServer: (response) =>
      Effect.sync(() => {
        const client = state[response.clientId]
        if (response._tag === "ClientEnd") client.ends++
        if (response._tag === "Exit") {
          client.exits++
          if (client.ends > 0) client.isExitLate = true
        }
      })
  }).pipe(Effect.provideContext(handlers), Scope.provide(scope))
)

export const request = (client: Client) => {
  if (state[client].isRequested || state[client].isLeft || state[client].isEof || closing !== undefined) return
  state[client].isRequested = true
  world.fork(server.write(client, {
    _tag: "Request",
    id: client as RequestId,
    tag: "Wait",
    payload: { client },
    headers: {} as any
  }))
}

/** The client sends nothing anymore, and waits for the answers. */
export const eof = () => {
  if (state[1].isEof || closing !== undefined) return
  state[1].isEof = true
  world.fork(server.write(1, { _tag: "Eof" }))
}

/** The connection is gone. */
export const disconnect = () => {
  if (state[0].isLeft) return
  state[0].isLeft = true
  world.fork(server.disconnect(0))
}

export const respond = (client: Client) => {
  const run = answer[client]
  if (run === undefined) return
  answer[client] = undefined
  run()
}

export const close = () => {
  if (closing !== undefined) return
  closing = world.fork(Scope.close(scope, Exit.void))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** @leadsTo isClosed */
export const isClosing = () => closing !== undefined

const isClosed = () => closing !== undefined && closing.pollUnsafe() !== undefined

/** Nothing runs for a client that is gone, and nothing at all after the server closed. */
export const stopsHandlers = () =>
  !world.idle ||
  ((!state[0].isLeft || state[0].running === 0) && (!isClosed() || state.every(({ running }) => running === 0)))

/** The other client keeps its request when one leaves. */
export const keepsTheOther = () =>
  closing !== undefined || !state[1].isRequested || state[1].exits > 0 || state[1].running === 1

/** A client that sent Eof hears the end once, after its last answer. */
export const endsOnce = () =>
  state.every(({ ends, isExitLate }) => ends <= 1 && !isExitLate) &&
  (!world.idle || !state[1].isEof || state[1].running > 0 || state[1].ends === 1)

export const answersOnce = () => state.every(({ exits }) => exits <= 1)
