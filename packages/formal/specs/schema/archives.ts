/** Reads and writes archives of `effect/encoding/Tar` and `Zip`, for the laws on them. */
import * as Cause from "effect/Cause"
import type * as Channel from "effect/Channel"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Stream from "effect/Stream"

type AnyChannel = Channel.Channel<any, any, any, any, any, any, any>

export interface Read {
  /** Each entry as text: its header, and its bytes in hex unless they were skipped. */
  readonly entries: ReadonlyArray<string>
  readonly error: string | undefined
}

const hex = (bytes: ReadonlyArray<number>) => bytes.map((byte) => byte.toString(16).padStart(2, "0")).join("")

const sorted = (_key: string, value: any) =>
  value !== null && typeof value === "object" && !Array.isArray(value)
    ? Object.fromEntries(Object.entries(value).sort(([a], [b]) => a < b ? -1 : 1))
    : value

export const showEntry = (header: object, bytes: Uint8Array | undefined) =>
  JSON.stringify(header, sorted) + (bytes === undefined ? " skipped" : ` ${hex([...bytes])}`)

/** An entry that fails in its body is not in `entries`. */
export const read = (channel: AnyChannel, chunks: ReadonlyArray<Uint8Array>, skip = -1): Read => {
  const entries: Array<string> = []
  const exit = Effect.runSyncExit(
    Stream.fromIterable(chunks).pipe(
      Stream.rechunk(1),
      Stream.pipeThroughChannel(channel),
      Stream.runForEach((entry: any) => {
        if (entries.length === skip) return Effect.sync(() => entries.push(showEntry(entry.header, undefined)))
        const bytes: Array<number> = []
        return Stream.runForEach(entry.body, (chunk: any) => Effect.sync(() => bytes.push(...chunk))).pipe(
          Effect.andThen(Effect.sync(() => entries.push(showEntry(entry.header, new Uint8Array(bytes)))))
        )
      })
    ) as Effect.Effect<void, any>
  )
  if (Exit.isSuccess(exit)) return { entries, error: undefined }
  const error: any = Cause.squash(exit.cause)
  return { entries, error: `${error._tag} ${error.kind} ${error.message}` }
}

/** The bytes of the archive, or the kind of the error. */
export const write = (channel: AnyChannel, entries: ReadonlyArray<unknown>): Uint8Array | string => {
  const bytes: Array<number> = []
  const exit = Effect.runSyncExit(
    Stream.fromIterable(entries).pipe(
      Stream.pipeThroughChannel(channel),
      Stream.runForEach((chunk: any) => Effect.sync(() => bytes.push(...chunk)))
    ) as Effect.Effect<void, any>
  )
  return Exit.isSuccess(exit) ? new Uint8Array(bytes) : (Cause.squash(exit.cause) as any).kind
}

export const written = (channel: AnyChannel, entries: ReadonlyArray<unknown>): Uint8Array => {
  const bytes = write(channel, entries)
  if (typeof bytes === "string") throw new Error(`the archive fails with ${bytes}`)
  return bytes
}

/** The bytes cut at these offsets. */
export const cutAt = (bytes: Uint8Array, offsets: ReadonlyArray<number>): Array<Uint8Array> => {
  const at = [0, ...offsets.filter((offset) => offset > 0 && offset < bytes.length), bytes.length]
  return at.slice(1).map((end, index) => bytes.slice(at[index], end))
}

/** The bytes in chunks of one width. */
export const every = (bytes: Uint8Array, width: number): Array<Uint8Array> =>
  cutAt(bytes, Array.from({ length: Math.floor(bytes.length / width) }, (_, index) => (index + 1) * width))
