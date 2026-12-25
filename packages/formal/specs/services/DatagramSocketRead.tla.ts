// @heap 10000
// @mutant socket/DatagramSocket.ts :: if (!this.sliding) return => if (!this.sliding) return void (this.head = 1)
// @mutant socket/DatagramSocket.ts :: this.head = head + 1 === buffer.length ? 0 : head + 1 => this.head = head + 1
// @mutant socket/DatagramSocket.ts :: if (this.waiter === fiber) return this.promoteWaiter() => if (this.waiter === fiber) return
// @mutant socket/DatagramSocket.ts :: for (let i = 0; i < waiters.length; i++) waiters[i].evaluate(failure as any) => void waiters
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
import * as DatagramSocket from "effect/socket/DatagramSocket"
import { World } from "../../src/World.ts"

const capacity = 2
const packets = 5
const pulls = 3

const world = new World()
let events: DatagramSocket.BackingEvents | undefined = undefined as DatagramSocket.BackingEvents | undefined
let closes = 0
let lost = 0
let arrived = 0
let first = 1
let taken = 0
let last = 0
let isOrdered = true
let hasFailed = false
let isClosed = false
let started = 0

type Pull = Fiber.Fiber<ReadonlyArray<DatagramSocket.Datagram>, DatagramSocket.DatagramSocketError>
/** The pulls that wait, the oldest first. */
let waiting: ReadonlyArray<Pull> = []

/** Every check starts once with each. */
let kind!: "sliding" | "dropping"

const scope = Scope.makeUnsafe()
const socket = world.sync(
  DatagramSocket.makeFromBackingSocket((given) => {
    events = given
    return Effect.succeed({
      address: { host: "127.0.0.1", port: 1 },
      send: (_payload, _destination, done) => done(),
      sendMany: (_payloads, _destinations, done) => done(),
      joinMulticast: () => Effect.succeed(() => Effect.void),
      close: () => {
        closes++
      }
    })
  }, { receiveBuffer: { capacity, strategy: kind } })
)
const reader = world.sync(Scope.provide(socket.reader, scope))

const getSize = () => isClosed ? 0 : arrived - taken - reader.dropped()

const onPulled = (exit: Exit.Exit<ReadonlyArray<DatagramSocket.Datagram>, unknown> | undefined) => {
  if (exit?._tag !== "Success") return
  for (const datagram of exit.value) {
    const packet = datagram.payload[0]
    if (packet !== first) isOrdered = false
    first = packet + 1
    last = packet
    taken++
  }
  first = arrived + 1
}

export const packet = () => {
  if (arrived === packets || hasFailed) return
  const size = getSize()
  arrived++
  events!.onPacket(Uint8Array.of(arrived), "127.0.0.1", 2)
  const oldest = waiting[0]
  if (oldest !== undefined) {
    first = arrived
    waiting = waiting.slice(1)
    onPulled(oldest.pollUnsafe())
    if (last !== arrived) isOrdered = false
  } else if (size === 0) {
    first = arrived
  } else if (size === capacity && kind === "sliding") {
    first++
  }
}

export const pull = () => {
  if (started === pulls) return
  started++
  const fiber = world.fork(reader.pull)
  const exit = fiber.pollUnsafe()
  if (exit === undefined) waiting = [...waiting, fiber]
  onPulled(exit)
}

export const cancel = (index: 0 | 1 | 2) => {
  if (index >= waiting.length) return
  waiting[index].interruptUnsafe()
  waiting = waiting.filter((_, i) => i !== index)
}

let failedPulls: ReadonlyArray<Pull> = []

export const fail = () => {
  if (hasFailed) return
  hasFailed = true
  failedPulls = waiting
  waiting = []
  events!.onReadError(
    new DatagramSocket.DatagramSocketError({
      reason: new DatagramSocket.DatagramSocketReadError({ kind: "Unknown", cause: "broken" })
    })
  )
}

/** Ends the reader. */
export const close = () => {
  if (isClosed) return
  lost = getSize()
  isClosed = true
  hasFailed = true
  if (waiting.length > 0) failedPulls = waiting
  waiting = []
  first = arrived + 1
  world.sync(Scope.close(scope, Exit.void))
}

export const inOrder = () => isOrdered

export const closesOnce = () => closes === (isClosed ? 1 : 0)

/**
 * Everybody who waits hears of an error. A fiber that the first one interrupts then would be resumed in its cleanup:
 * `services-datagram-cleanup-cut`. Nobody interrupts another one here.
 */
export const failsAll = () => failedPulls.every((fiber) => fiber.pollUnsafe()?._tag === "Failure")

export const onlyWaitsWhenEmpty = () => waiting.length === 0 || (getSize() === 0 && !hasFailed)

/** @refines ./DatagramQueueTwo.tla */
export const spec = () => ({
  isSliding: kind === "sliding",
  arrived,
  first,
  size: getSize(),
  taken,
  dropped: reader.dropped(),
  lost,
  last,
  waiting: waiting.length,
  hasFailed
})
