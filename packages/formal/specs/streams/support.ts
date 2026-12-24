/**
 * Sources and helpers that the stream models share.
 *
 * @since 4.0.0
 */
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Stream from "effect/Stream"

/**
 * A stream of the chunks of `chunks` that yields before each pull ends, so
 * that a pull takes a scheduler step of its own. `onPull` sees the index of
 * each chunk as it is produced, and `end` replaces the end of the stream.
 *
 * @since 4.0.0
 */
export const source = <A, E = never>(
  chunks: ReadonlyArray<ReadonlyArray<A>>,
  options?: {
    readonly onPull?: ((index: number) => void) | undefined
    readonly end?: Effect.Effect<never, E | Cause.Done<void>> | undefined
  }
): Stream.Stream<A, E> =>
  Stream.fromPull(Effect.sync(() => {
    let index = 0
    return Effect.flatMap(Effect.yieldNow, (): Effect.Effect<any, E | Cause.Done<void>> => {
      if (index >= chunks.length) return options?.end ?? Cause.done()
      options?.onPull?.(index)
      return Effect.succeed(chunks[index++])
    })
  }))
