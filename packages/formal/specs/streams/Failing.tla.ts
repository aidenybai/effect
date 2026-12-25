// @mutant Stream.ts :: yield* predicate(arr[i], index++) => yield* predicate(arr[0], index++)
// When the function of an effectful operator fails for an element, the elements before it were
// already accepted, so the consumer sees what the operator made of them, and then the failure.
import * as Effect from "effect/Effect"
import * as Result from "effect/Result"
import * as Stream from "effect/Stream"
import { type Bit, chunked, cut, type End, firstIndex, number, observe, once, same, scan } from "./laws.ts"

type Bits = ReadonlyArray<Bit>
type Cuts = 0 | 1 | 2 | 3

const isOdd = (value: number) => value % 2 === 1

/** Fails for an odd element. */
const even = <A>(value: number, result: A): Effect.Effect<A, string> =>
  isOdd(value) ? Effect.fail("odd") : Effect.succeed(result)

export const failing = (bits: Bits, cuts: Cuts, end: End) =>
  once(() => {
    const all = number(bits)
    const chunks = cut(all, cuts)
    const input = chunked(chunks, end)
    const odd = firstIndex(all, isOdd)
    const before = all.slice(0, odd)
    const last = odd < all.length ? "odd" : end
    const states = scan(before, 0, (state, value) => state + value)
    same("mapEffect", observe(Stream.mapEffect(input, (value) => even(value, value))), { out: before, end: last })
    same("tap", observe(Stream.tap(input, (value) => even(value, undefined))), { out: before, end: last })
    same(
      "flatMap",
      observe(Stream.flatMap(input, (value) => isOdd(value) ? Stream.fail("odd") : Stream.fromArrays([value], [9]))),
      { out: before.flatMap((value) => [value, 9]), end: last }
    )
    same(
      "scanEffect",
      observe(Stream.scanEffect(input, () => 0, (state, value) => even(value, state + value))),
      { out: states, end: last }
    )
    same(
      "mapAccumEffect",
      observe(Stream.mapAccumEffect(input, () => 0, (state, value) => even(value, [state + value, [value]] as const))),
      { out: before, end: last }
    )
    same("dropWhileEffect", observe(Stream.dropWhileEffect(input, (value) => even(value, true))), {
      out: [],
      end: last
    })
    const each: Array<number> = []
    same(
      "runForEach",
      Effect.runSync(Effect.match(
        Stream.runForEach(input, (value) =>
          even(value, undefined).pipe(Effect.tap(() => Effect.sync(() => each.push(value))))),
        {
          onSuccess: () =>
            "done",
          onFailure: (error) => error
        }
      )),
      last
    )
    same("runForEach elements", each, before)

    // The next five drop the elements of the same chunk that they had accepted, so what the
    // consumer sees depends on the chunks (notShown in notes.json). A failure at the start of a
    // chunk doesn't show it.
    const isVisible = (index: number) => index >= all.length || chunks.some((chunk) => chunk[0] === all[index])
    // The first element is compared with nothing.
    const changed = Math.max(firstIndex(all.slice(1), isOdd) + 1, 1)
    if (isVisible(changed)) {
      same("changesWithEffect", observe(Stream.changesWithEffect(input, (value) => even(value, false))), {
        out: all.slice(0, changed),
        end: changed < all.length ? "odd" : end
      })
    }
    if (!isVisible(odd)) return
    same("filterEffect", observe(Stream.filterEffect(input, (value) => even(value, true))), { out: before, end: last })
    same(
      "filterMapEffect",
      observe(Stream.filterMapEffect(input, (value) => even(value, Result.succeed(value)))),
      { out: before, end: last }
    )
    same("takeWhileEffect", observe(Stream.takeWhileEffect(input, (value) => even(value, true))), {
      out: before,
      end: last
    })
    same("takeUntilEffect", observe(Stream.takeUntilEffect(input, (value) => even(value, false))), {
      out: before,
      end: last
    })
  })
