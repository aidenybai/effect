// @mutant ai/TranscriptionModel.ts :: const replay = buffer.slice() => const replay = buffer.slice(1)
// @mutant ai/TranscriptionModel.ts :: if (ended) Queue.endUnsafe(queue) => void ended
// @mutant ai/TranscriptionModel.ts :: dropUntil(received - maxBytes + frameSize - 1) => dropUntil(received - maxBytes - frameSize)
// @mutant ai/TranscriptionModel.ts :: id = String(nextId++) => id = String(nextId)
import * as AiError from "effect/ai/AiError"
import * as TranscriptionModel from "effect/ai/TranscriptionModel"
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Queue from "effect/Queue"
import * as References from "effect/References"
import * as Schedule from "effect/Schedule"
import * as Stream from "effect/Stream"
import { World } from "../../src/World.ts"
import { madeIn } from "./madeIn.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** Chunks of one sample each, and room for one of them. */
const chunks = 2
const room = 1
const maxSessions = 2

const world = new World()

let arrived = 0
let hasEnded = false
/** The number of samples before the last final segment. The rest is sent again. */
let settled = 0
let sessions = 0
/** What the current session took, from which sample on it had to, and whether its audio has ended. */
let taken: ReadonlyArray<number> = []
let from = 0
let isAudioOver = false
let updates: Queue.Queue<TranscriptionModel.SegmentUpdate, AiError.AiError | Cause.Done> | undefined
let sentUpdates = 0
let segments: ReadonlyArray<TranscriptionModel.SegmentUpdate> = []

const failure = AiError.make({
  module: "test",
  method: "transcribeLive",
  reason: new AiError.RateLimitError({})
})

const model = world.sync(TranscriptionModel.make({
  transcribe: () => Effect.die("not used"),
  transcribeLive: (options) =>
    Stream.unwrap(Effect.gen(function*() {
      const queue = yield* Queue.unbounded<TranscriptionModel.SegmentUpdate, AiError.AiError | Cause.Done>()
      sessions++
      taken = []
      from = Math.max(settled, arrived - room)
      isAudioOver = false
      updates = queue
      yield* options.audio.pipe(
        Stream.runForEach((bytes) =>
          Effect.sync(() => {
            for (let index = 0; index < bytes.length; index += 2) taken = [...taken, bytes[index]]
          })
        ),
        Effect.andThen(Effect.sync(() => {
          isAudioOver = true
        })),
        Effect.forkScoped
      )
      return Stream.fromQueue(queue)
    }))
}))

const audio = madeIn(world, Queue.unbounded<Uint8Array, Cause.Done>())

const fiber = world.fork(
  TranscriptionModel.transcribeLiveBuffered({
    audio: Stream.fromQueue(audio),
    format: { encoding: "pcm16", sampleRate: 1000, channels: 1 },
    maxDuration: room,
    strategy: "sliding",
    schedule: Schedule.recurs(1)
  }).pipe(
    Stream.runForEach((event) =>
      Effect.sync(() => {
        if (event._tag === "SegmentUpdate") segments = [...segments, event]
      })
    ),
    Effect.provideService(TranscriptionModel.TranscriptionModel, model),
    Effect.provideService(References.TracerEnabled, false)
  )
)

/** The tasks have one order, and nothing comes between them, so they run in the step of their event. */
const runAll = () => {
  while (world.runTask(0) || world.runTimer()) {
    // Runs until nothing is left.
  }
}
runAll()

export const speak = () => {
  if (hasEnded || arrived === chunks) return
  Queue.offerUnsafe(audio, new Uint8Array([arrived, 0]))
  arrived++
  runAll()
}

/** @fair */
export const hangUp = () => {
  if (hasEnded) return
  hasEnded = true
  Queue.endUnsafe(audio)
  runAll()
}

export const update = (isFinal: boolean) => {
  if (updates === undefined || taken.length === 0 || sentUpdates === 2) return
  sentUpdates++
  if (isFinal) settled = arrived
  Queue.offerUnsafe(updates, { _tag: "SegmentUpdate", id: "s", text: "text", final: isFinal })
  runAll()
}

export const drop = () => {
  if (updates === undefined || sessions === maxSessions) return
  const queue = updates
  updates = undefined
  Queue.failCauseUnsafe(queue, Cause.fail(failure))
  runAll()
}

/** @fair */
export const finish = () => {
  if (updates === undefined || !isAudioOver) return
  Queue.endUnsafe(updates)
  updates = undefined
  runAll()
}

/** A session gets the audio since the last final segment that still had room, and all that comes, each sample once. */
export const losesNothing = () =>
  taken.length === arrived - from && taken.every((sample, index) => sample === from + index)

/** A segment that was final gets no more updates: the ids of later sessions are new. */
export const keepsIds = () =>
  segments.every((segment, index) => !segment.final || !segments.slice(index + 1).some(({ id }) => id === segment.id))

/** @eventually */
export const settles = () => fiber.pollUnsafe() !== undefined
