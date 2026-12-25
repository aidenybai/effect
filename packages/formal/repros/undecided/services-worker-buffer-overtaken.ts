/**
 * `Worker.makePlatform` buffers messages "until the worker is ready" and posts them then. A `send` that runs while
 * the buffer is posted goes to the port at once, ahead of older messages that are still in the buffer: posting a
 * long buffer takes more than one turn of the scheduler. No doc, type or test says that messages keep their order.
 *
 * Prints `[ 2041, 3000, 2042 ]`. If messages keep their order, it should print that they arrived in order.
 */
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as Worker from "effect/workers/Worker"

const count = 3000
const received: Array<number> = []
let becomeReady = () => {}
const platform = Worker.makePlatform<{ postMessage(message: readonly [0, number]): void }>()({
  setup: ({ worker }) => Effect.succeed(worker),
  listen: ({ emit }) =>
    Effect.sync(() => {
      becomeReady = () => emit([0])
    })
})

const program = Effect.gen(function*() {
  const worker = yield* platform.spawn<number, number>(0)
  for (let i = 0; i < count; i++) yield* worker.send(i)
  const running = yield* Effect.forkChild(worker.run(() => Effect.void))
  yield* Effect.sleep(1)
  const sender = yield* Effect.forkChild(Effect.gen(function*() {
    for (let i = count; i < count + 20; i++) {
      yield* Effect.yieldNow
      yield* worker.send(i)
    }
  }))
  becomeReady()
  yield* Fiber.join(sender)
  yield* Effect.sleep(20)
  yield* Fiber.interrupt(running)
})

await Effect.runPromise(
  program.pipe(
    Effect.provideService(Worker.Spawner, () => ({
      postMessage: (message: readonly [0, number]) => {
        received.push(message[1])
      }
    }))
  )
)
const index = received.findIndex((message, i) => message !== i)
if (index === -1) {
  console.log("The messages arrived in order")
} else {
  console.log(received.slice(index - 1, index + 2))
  process.exitCode = 1
}
