// @heap 10000
// @mutant rpc/RpcServer.ts :: return Effect.andThen(write, latch.await) => return write
// @mutant rpc/RpcClient.ts :: dropped.length > 0 ? Effect.void : options.onFromClient({ => options.onFromClient({
// @mutant rpc/RpcServer.ts :: fiber.interruptUnsafe(requestFiber.id, RpcSchema.ClientAbort.annotation) => fiber.id
import type * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Queue from "effect/Queue"
import * as Rpc from "effect/rpc/Rpc"
import * as RpcClient from "effect/rpc/RpcClient"
import * as RpcGroup from "effect/rpc/RpcGroup"
import type { FromClient, FromServer, RequestId } from "effect/rpc/RpcMessage"
import * as RpcServer from "effect/rpc/RpcServer"
import * as Schema from "effect/Schema"
import * as Scope from "effect/Scope"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"

const count = 3

const world = new World()
const group = RpcGroup.make(Rpc.make("Count", { success: Schema.Number, stream: true }))
type Count = RpcGroup.Rpcs<typeof group>

let toServer: Array<FromClient<Count>> = []
let toClient: Array<FromServer<Count>> = []
let sent = 0
let acknowledged = 0
let isDone = false
let isInterrupted = false
let isReleased = false
let state: "open" | "ended" | "cancelled" = "open"
/** What the reader took. */
let taken: Array<number> = []

const handlers = world.sync(group.toHandlers({
  Count: () =>
    Stream.fromArrays([0], [1], [2]).pipe(
      Stream.ensuring(Effect.sync(() => {
        isReleased = true
      }))
    )
}))

const scope = Scope.makeUnsafe()
const server = world.sync(
  RpcServer.makeNoSerialization(group, {
    disableTracing: true,
    onFromServer: (response) =>
      Effect.sync(() => {
        if (response._tag === "Chunk") sent++
        if (response._tag === "Exit") isDone = true
        toClient = [...toClient, response]
      })
  }).pipe(Effect.provideContext(handlers), Scope.provide(scope))
)
const client = world.sync(
  RpcClient.makeNoSerialization(group, {
    disableTracing: true,
    generateRequestId: () => 0 as RequestId,
    onFromClient: ({ message }) =>
      Effect.sync(() => {
        toServer = [...toServer, message]
      })
  }).pipe(Scope.provide(scope))
)

const readerScope = Scope.makeUnsafe()
const queue: Queue.Dequeue<number, Cause.Done> = world.sync(
  client.client.Count(undefined, { asQueue: true, streamBufferSize: 1 }).pipe(Scope.provide(readerScope)) as any
)

/** @fair */
export const take = () => {
  if (state === "cancelled") return false
  const exit = Queue.takeUnsafe(queue)
  if (exit === undefined || exit._tag === "Failure") return false
  taken = [...taken, exit.value]
}

/** The reader goes away. */
export const cancel = () => {
  if (state !== "open") return false
  world.sync(Scope.close(readerScope, Exit.void))
  state = "cancelled"
}

/** @fair */
export const deliverToServer = () => {
  if (toServer.length === 0) return false
  const [message, ...rest] = toServer
  toServer = rest
  if (message._tag === "Interrupt") isInterrupted = true
  if (message._tag === "Ack") acknowledged++
  world.fork(server.write(0, message))
}

/** @fair */
export const deliverToClient = () => {
  if (toClient.length === 0) return false
  const [message, ...rest] = toClient
  toClient = rest
  if (message._tag === "Exit" && state === "open") state = "ended"
  world.fork(client.write(message))
}

/** @fair */
export const run = (index: 0 | 1 | 2) => {
  world.runTask(index)
}

/** The reader gets every item once and in order. */
export const isInOrder = () => taken.every((item, index) => item === index)

export const seesTheEnd = () => {
  const exit = state === "cancelled" ? undefined : Queue.isFullUnsafe(queue) ? undefined : (queue as any).state.exit
  return exit === undefined || Queue.sizeUnsafe(queue) > 0 || taken.length === count
}

/** The stream is over, and what it held is released. */
export const releases = () => !isDone || isReleased

/** @eventually */
export const ends = () => isDone && (state === "cancelled" || taken.length === count)

/** @refines ./RpcStreamPrograms.tla FairSpec */
export const spec = () => {
  const hasAck = toServer.some((message) => message._tag === "Ack")
  return {
    server: isDone ? "done" : isInterrupted ? "stopping" : acknowledged < sent ? "waiting" : "ready",
    sent,
    isChunkDown: toClient.some((message) => message._tag === "Chunk"),
    exits: toClient.filter((message) => message._tag === "Exit").length,
    isAckUp: hasAck,
    isInterruptUp: toServer.some((message) => message._tag === "Interrupt"),
    client: state,
    isHeld: state === "open" && ((queue as any).state.offers?.size ?? 0) > 0,
    buffered: state === "cancelled" ? 0 : Queue.sizeUnsafe(queue),
    taken: taken.length
  }
}
