// @heap 10000
// @mutant rpc/RpcClient.ts :: if (awaitingResponse && clock.currentTimeMillisUnsafe() - lastSeen > timeoutMillis) return latch.open => if (clock.currentTimeMillisUnsafe() - lastSeen >= timeoutMillis) return latch.open
// @mutant rpc/RpcClient.ts :: pinger.onFrame() => pinger.timeout
import * as Effect from "effect/Effect"
import * as RpcClient from "effect/rpc/RpcClient"
import * as RpcSerialization from "effect/rpc/RpcSerialization"
import * as Scope from "effect/Scope"
import * as Socket from "effect/socket/Socket"
import { World } from "../../src/World.ts"

const interval = 2
const timeout = 3
const limit = 9

const world = new World()
let lastSeen = 0
let isAwaiting = false
let isDead = false
/** Gives the client a frame. */
let receive: ((frame: string) => void) | undefined

const writer: Socket.Writer = {
  write: () =>
    Effect.sync(() => {
      isAwaiting = true
    }),
  writeAll: () => Effect.void
}
const socket = Socket.make({
  reader: Effect.succeed({
    pull: Effect.callback<readonly [string]>((resume) => {
      receive = (frame) => resume(Effect.succeed([frame]))
    }),
    upgrade: () => Effect.void
  }),
  writer: Effect.succeed(writer)
})
const serialization = RpcSerialization.RpcSerialization.of({
  ...RpcSerialization.json,
  makeUnsafe: () => ({
    decode: () => [{ _tag: "Pong" }],
    encode: () => "ping"
  })
})

world.fork(
  RpcClient.makeProtocolSocket({
    pingInterval: interval,
    pingTimeout: timeout,
    onPingTimeout: Effect.sync(() => {
      isDead = true
    })
  }).pipe(
    Effect.provideService(Socket.Socket, socket),
    Effect.provideService(RpcSerialization.RpcSerialization, serialization),
    Scope.provide(Scope.makeUnsafe())
  )
)

const runTasks = () => {
  while (world.runBatch()) {
    // Everything that a frame or a timer starts takes no time.
  }
}
runTasks()

const getNext = () => world.timers[0].at

/** @fair */
export const tick = () => {
  if (isDead) return
  world.runTimer()
  runTasks()
}

export const frame = (delay: 0 | 1 | 2) => {
  if (isDead || receive === undefined || world.now + delay > getNext()) return
  world.now += delay
  lastSeen = world.now
  isAwaiting = false
  receive("pong")
  runTasks()
}

/** @constraint */
export const isInTime = () => world.now <= limit

export const onlyWhenSilent = () => !isDead || world.now - lastSeen > timeout

/** @refines ./RpcPingTimes.tla */
export const spec = () => ({
  now: world.now,
  next: isDead ? world.now + interval : getNext(),
  lastSeen,
  isAwaiting,
  isDead
})
