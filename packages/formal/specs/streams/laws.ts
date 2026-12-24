/**
 * Helpers for the laws of the pure stream operators: chunked inputs with known
 * positions, an observer, and the list functions the operators should agree with.
 *
 * @since 4.0.0
 */
import * as Effect from "effect/Effect"
import * as Stream from "effect/Stream"
import { check } from "../../src/World.ts"

/**
 * @since 4.0.0
 */
export type Bit = 0 | 1

/**
 * @since 4.0.0
 */
export type End = "done" | "boom"

/**
 * What a consumer sees of a stream: every element, then how it ended.
 *
 * @since 4.0.0
 */
export interface Seen<A> {
  readonly out: ReadonlyArray<A>
  readonly end: string
}

/**
 * Numbers the bits, so that equal bits stay different elements: `value % 2` is
 * the bit and `value >> 1` the position.
 *
 * @since 4.0.0
 */
export const number = (bits: ReadonlyArray<Bit>): Array<number> => bits.map((bit, index) => index * 2 + bit)

/**
 * Cuts a list into chunks, after the element at `index` when bit `index` of
 * `cuts` is set. The numbers below 2 ** (length - 1) give every chunking once.
 *
 * @since 4.0.0
 */
export const cut = <A>(all: ReadonlyArray<A>, cuts: number): Array<Array<A>> => {
  const chunks: Array<Array<A>> = []
  for (let index = 0; index < all.length; index++) {
    if (index > 0 && Math.floor(cuts / 2 ** (index - 1)) % 2 === 0) chunks[chunks.length - 1].push(all[index])
    else chunks.push([all[index]])
  }
  return chunks
}

/**
 * A stream of the chunks that ends or fails afterwards.
 *
 * @since 4.0.0
 */
export const chunked = <A>(chunks: ReadonlyArray<ReadonlyArray<A>>, end: End): Stream.Stream<A, string> =>
  end === "done" ? Stream.fromArrays(...chunks) : Stream.concat(Stream.fromArrays(...chunks), Stream.fail(end))

/**
 * @since 4.0.0
 */
export const observe = <A>(stream: Stream.Stream<A, string>): Seen<A> => {
  const out: Array<A> = []
  const end = Effect.runSync(
    Effect.match(
      Stream.runForEach(stream, (value) =>
        Effect.sync(() => {
          out.push(value)
        })),
      { onSuccess: () => "done", onFailure: (error) => error }
    )
  )
  return { out, end }
}

/**
 * Whether a law has run since the start.
 *
 * @since 4.0.0
 */
export const guard = { isDone: false }

/**
 * Checks laws one call at a time. Running an effect takes a fiber id, so
 * without the flag every call would lead to a new state.
 *
 * @since 4.0.0
 */
export const once = (law: () => void) => {
  if (guard.isDone) return
  guard.isDone = true
  law()
}

/**
 * @since 4.0.0
 */
export const same = (name: string, actual: unknown, expected: unknown) => {
  const left = JSON.stringify(actual)
  const right = JSON.stringify(expected)
  check(left === right, `${name} gives ${left} instead of ${right}`)
}

/**
 * @since 4.0.0
 */
export const grouped = <A>(all: ReadonlyArray<A>, size: number): Array<Array<A>> => {
  const groups: Array<Array<A>> = []
  for (let index = 0; index < all.length; index += size) groups.push(all.slice(index, index + size))
  return groups
}

/**
 * The windows of `size` elements that start every `step` elements, then the
 * elements behind the last full window that no window has shown.
 *
 * @since 4.0.0
 */
export const sliding = <A>(all: ReadonlyArray<A>, size: number, step: number): Array<Array<A>> => {
  const windows: Array<Array<A>> = []
  let start = 0
  for (; start + size <= all.length; start += step) windows.push(all.slice(start, start + size))
  const shown = start === 0 ? 0 : start - step + size
  if (shown < all.length && start < all.length) windows.push(all.slice(start))
  return windows
}

/**
 * The non-empty runs between the elements that match.
 *
 * @since 4.0.0
 */
export const split = <A>(all: ReadonlyArray<A>, matches: (value: A) => boolean): Array<Array<A>> => {
  const runs: Array<Array<A>> = []
  let run: Array<A> = []
  for (const value of all) {
    if (!matches(value)) {
      run.push(value)
      continue
    }
    if (run.length > 0) runs.push(run)
    run = []
  }
  if (run.length > 0) runs.push(run)
  return runs
}

/**
 * The maximal runs of neighbours with equal keys.
 *
 * @since 4.0.0
 */
export const adjacent = <A, K>(all: ReadonlyArray<A>, key: (value: A) => K): Array<[K, Array<A>]> => {
  const groups: Array<[K, Array<A>]> = []
  for (const value of all) {
    const last = groups[groups.length - 1]
    if (last !== undefined && last[0] === key(value)) last[1].push(value)
    else groups.push([key(value), [value]])
  }
  return groups
}

/**
 * Every state of a fold, the initial one first.
 *
 * @since 4.0.0
 */
export const scan = <A, S>(all: ReadonlyArray<A>, initial: S, step: (state: S, value: A) => S): Array<S> => {
  const states = [initial]
  for (const value of all) states.push(step(states[states.length - 1], value))
  return states
}

/**
 * The index of the first match, or the length.
 *
 * @since 4.0.0
 */
export const firstIndex = <A>(all: ReadonlyArray<A>, matches: (value: A) => boolean): number => {
  const index = all.findIndex(matches)
  return index === -1 ? all.length : index
}
