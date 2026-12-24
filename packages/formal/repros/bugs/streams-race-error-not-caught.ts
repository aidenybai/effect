// Stream.race: "a failure or completion from one side before the other side emits does not win the
// race unless both sides fail or complete before emitting". When one side is empty and the other one
// fails, the race fails with the error, but Stream.catch, orElseSucceed and catchCause can't
// recover from it, although it is in the error type. The cause of the race holds both the hidden
// Cause.Done of the empty side and the failure, and the recovery operators take any cause with a Done
// in it for a normal end. In effect 3.x the same program recovers.
import * as Effect from "effect/Effect"
import * as Stream from "effect/Stream"

const failing: Stream.Stream<number, "boom"> = Stream.fail("boom")

const recovered: Stream.Stream<string | number> = Stream.race(Stream.empty, failing).pipe(
  Stream.catch((error) => Stream.make(`caught ${error}`))
)

const exit = await Effect.runPromiseExit(Stream.runCollect(recovered))
console.log(String(exit))
process.exit(exit._tag === "Failure" ? 1 : 0)
