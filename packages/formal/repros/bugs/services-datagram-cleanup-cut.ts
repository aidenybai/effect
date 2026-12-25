/**
 * The docs of `Effect.ensuring` say that its finalizer "is guaranteed to be executed" once the effect started.
 *
 * Several fibers can wait in the `pull` of one datagram socket, and an error or the end of its scope fails all of
 * them. `ReaderState.failWaiters` resumes them one after the other from a copy of the list. When the first one
 * interrupts the others, as `Effect.all` does, the loop then resumes a fiber that is no longer in `pull` but in the
 * middle of its cleanup: the effect that the cleanup waits for ends at once with the error of the socket.
 *
 * Prints `[ "a: released", "b: release starts" ]`. It should also print "b: released".
 */
import * as Effect from "effect/Effect"
import * as DatagramSocket from "effect/socket/DatagramSocket"

const log: Array<string> = []
let events: DatagramSocket.BackingEvents | undefined = undefined as DatagramSocket.BackingEvents | undefined

const program = Effect.gen(function*() {
  const socket = yield* DatagramSocket.makeFromBackingSocket((given) => {
    events = given
    return Effect.succeed({
      address: { host: "127.0.0.1", port: 1 },
      send: () => {},
      sendMany: () => {},
      joinMulticast: () => Effect.succeed(() => Effect.void),
      close: () => {}
    })
  })
  const { pull } = yield* socket.reader
  const a = pull.pipe(Effect.ensuring(Effect.sync(() => {
    log.push("a: released")
  })))
  const b = pull.pipe(Effect.ensuring(Effect.gen(function*() {
    log.push("b: release starts")
    yield* Effect.sleep(20)
    log.push("b: released")
  })))
  yield* Effect.sync(() =>
    events!.onReadError(
      new DatagramSocket.DatagramSocketError({
        reason: new DatagramSocket.DatagramSocketReadError({ kind: "Unknown", cause: new Error("broken") })
      })
    )
  ).pipe(Effect.delay(5), Effect.forkChild)
  yield* Effect.exit(Effect.all([a, b], { concurrency: 2 }))
  yield* Effect.sleep(50)
}).pipe(Effect.scoped)

await Effect.runPromise(program)
console.log(log)
if (!log.includes("b: released")) process.exitCode = 1
