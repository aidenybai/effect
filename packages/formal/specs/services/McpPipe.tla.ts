// @heap 10000
// @mutant ai/McpClient.ts :: Deferred.await(drained).pipe(Effect.timeoutOption(CLOSE_TIMEOUT)) => Effect.void
// @mutant ai/McpClient.ts :: done ? Effect.void : write(cancelled(message.id)).pipe(Effect.ignore) => Effect.void
// @mutant ai/McpClient.ts :: buffer = buffer.slice(start) => buffer = ""
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as McpClient from "effect/ai/McpClient"
import type * as McpClientError from "effect/ai/McpClientError"
import * as McpProtocol from "effect/ai/McpProtocol"
import type * as McpSchema from "effect/ai/McpSchema"
import type * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as ChildProcess from "effect/process/ChildProcess"
import * as Spawner from "effect/process/ChildProcessSpawner"
import * as Queue from "effect/Queue"
import * as Scope from "effect/Scope"
import * as Sink from "effect/Sink"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { madeIn } from "./madeIn.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

type Id = 1 | 2

const world = new World()

/** What the server read and wrote. */
let asked: ReadonlyArray<number> = []
let cancelled: ReadonlyArray<number> = []
let answered: ReadonlyArray<number> = []
let interrupted: ReadonlyArray<number> = []
/** What the server wrote and the client didn't get yet, up to the end of the output. */
let pipe: ReadonlyArray<string> = []
let hasExited = false
let isClosed = false

const stdout = madeIn(world, Queue.unbounded<Uint8Array, Cause.Done>())
const exitCode = madeIn(world, Queue.unbounded<Spawner.ExitCode>())

const spawner = Spawner.make(() =>
  Effect.succeed(Spawner.makeHandle({
    exitCode: Effect.tap(Queue.peek(exitCode), Effect.void),
    kill: () => Effect.void,
    stdout: Stream.fromQueue(stdout),
    stderr: Stream.empty,
    stdin: Sink.forEach((bytes: Uint8Array) =>
      Effect.sync(() => {
        for (const line of new TextDecoder().decode(bytes).split("\n")) {
          if (line === "") continue
          const message = JSON.parse(line)
          if (message.method === "notifications/cancelled") cancelled = cancelled.concat(message.params.requestId)
          else asked = asked.concat(message.id)
        }
      })
    )
  } as never))
)

const scope = world.sync(Scope.make())
const transport = madeIn(
  world,
  McpClient.stdio({ command: ChildProcess.make("server"), protocol: McpProtocol.v2025_11_25 }).pipe(
    Effect.provideService(Spawner.ChildProcessSpawner, spawner),
    Scope.provide(scope),
    Effect.orDie
  )
)

const fibers: Array<Fiber.Fiber<McpSchema.JsonRpcResponse, McpClientError.McpClientError> | undefined> = [
  undefined,
  undefined
]

/** The tasks of an event have one order, and run in its step. */
const runAll = () => {
  while (world.runTask(0)) {
    // Runs until nothing is left.
  }
}
runAll()

export const request = (id: Id) => {
  if (fibers[id - 1] !== undefined || (id === 2 && fibers[0] === undefined)) return
  fibers[id - 1] = world.fork(transport.request({ jsonrpc: "2.0", id, method: "tools/list", params: {} }))
  runAll()
}

/** The output of a server that ended arrives before the client gives up on it. @fair */
export const wake = () => {
  if (pipe.length === 0 && world.runTimer()) runAll()
}

/** The server answers in any order, the second in two pieces. */
export const answer = (id: Id) => {
  if (hasExited || !asked.includes(id) || answered.includes(id)) return
  answered = [...answered, id]
  const line = `${JSON.stringify({ jsonrpc: "2.0", id, result: { of: id } })}\n`
  pipe = pipe.concat(id === 2 ? [line.slice(0, 20), line.slice(20)] : [line])
}

const receive = () => {
  const [text, ...rest] = pipe
  if (text === undefined) return
  pipe = rest
  if (text === "end") Queue.endUnsafe(stdout)
  else Queue.offerUnsafe(stdout, new TextEncoder().encode(text))
}

/** @fair */
export const deliver = () => {
  receive()
  runAll()
}

/** The server ends. What it wrote before is still in the pipe. */
export const exit = () => {
  if (hasExited || isClosed) return
  hasExited = true
  Queue.offerUnsafe(exitCode, Spawner.ExitCode(0))
  pipe = pipe.concat("end")
  runAll()
}

/** The first request is interrupted, maybe in the turn in which output arrives. */
export const interrupt = (isReceiving: boolean) => {
  if (interrupted.length > 0 || fibers[0] === undefined || fibers[0].pollUnsafe() !== undefined) return
  interrupted = [1]
  if (isReceiving) receive()
  fibers[0].interruptUnsafe()
  runAll()
}

export const close = () => {
  if (isClosed || hasExited) return
  isClosed = true
  world.fork(Scope.close(scope, Exit.void))
  runAll()
}

/** Each request gets the answer with its own number, or fails. */
export const matchesAnswers = () =>
  fibers.every((fiber, index) => {
    const exit = fiber?.pollUnsafe()
    if (exit?._tag !== "Success") return true
    const id = index + 1
    return answered.includes(id) && "result" in exit.value && (exit.value.result as { of: number }).of === id
  })

/** An answer that was written before the server ended isn't lost. */
export const keepsAnswers = () =>
  isClosed || fibers.every((fiber, index) => {
    const exit = fiber?.pollUnsafe()
    return exit === undefined || exit._tag === "Success" || interrupted.includes(index + 1) ||
      !answered.includes(index + 1)
  })

/** The server hears of an interrupted request only, and only after it was asked. */
export const cancelsInterrupted = () =>
  cancelled.length <= interrupted.length && cancelled.every((id) => interrupted.includes(id) && asked.includes(id))

const isToldOrGone = () =>
  fibers[0]?.pollUnsafe() !== undefined &&
  (cancelled.length === 1 || !asked.includes(1) || answered.includes(1) || hasExited || isClosed)

/** Unless there was an answer or the server is gone, it hears of an interrupt. @leadsTo isToldOrGone */
export const isInterrupted = () => interrupted.length > 0 && !isToldOrGone()

const isNobodyWaiting = () => fibers.every((fiber) => fiber === undefined || fiber.pollUnsafe() !== undefined)

/** Nobody waits for a server that is gone. @leadsTo isNobodyWaiting */
export const isServerGone = () => (hasExited || isClosed) && !isNobodyWaiting()
