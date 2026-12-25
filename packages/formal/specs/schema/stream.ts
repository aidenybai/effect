/** Runs a decoder of `effect/encoding` on chunks, for the laws of this area. */
import * as Cause from "effect/Cause"
import type * as Channel from "effect/Channel"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Stream from "effect/Stream"

export interface Outcome {
  readonly items: ReadonlyArray<unknown>
  /** The error without its stack, or `undefined` when the stream ends. */
  readonly error: string | undefined
}

type AnyChannel = Channel.Channel<any, any, any, any, never, any, any>

const describe = (value: any): string =>
  JSON.stringify(value, (key, field) => key === "stack" || key === "cause" ? undefined : field)

/** Sends each chunk on its own, as a socket does. */
export const run = (channel: AnyChannel, chunks: ReadonlyArray<unknown>): Outcome => {
  const items: Array<unknown> = []
  const exit = Effect.runSyncExit(
    Stream.fromIterable(chunks).pipe(
      Stream.rechunk(1),
      Stream.pipeThroughChannel(channel as any),
      Stream.runForEach((item) => Effect.sync(() => items.push(item)))
    ) as Effect.Effect<void, unknown>
  )
  return { items, error: Exit.isSuccess(exit) ? undefined : describe(Cause.squash(exit.cause)) }
}

/** The text in one chunk, in every pair of chunks, and one character at a time. */
export const splits = <T extends string | Uint8Array>(text: T): Array<Array<T>> => {
  const slice = (from: number, to: number) => text.slice(from, to) as T
  const all = [Array.from({ length: text.length }, (_, index) => slice(index, index + 1))]
  for (let cut = 1; cut < text.length; cut++) all.push([slice(0, cut), slice(cut, text.length)])
  return all
}

/** Whether every split of `text` gives the outcome of the whole text. */
export const isSplitInvariant = (
  decoder: () => AnyChannel,
  text: string | Uint8Array,
  show: (outcome: Outcome) => string = JSON.stringify
): boolean => {
  const whole = show(run(decoder(), text.length === 0 ? [] : [text]))
  return splits(text).every((chunks) => show(run(decoder(), chunks)) === whole)
}
