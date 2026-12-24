// @mutant Stream.ts :: if (dropped <= count) return pump => if (dropped < count) return pump
// @mutant Stream.ts :: MutableList.takeNVoid(list, list.length - count) => MutableList.takeNVoid(list, arr.length)
// The operators that keep a part of a stream agree with the same part of the list of all elements,
// for every way to cut the input into chunks, and whether the input ends or fails.
import * as Effect from "effect/Effect"
import * as Result from "effect/Result"
import * as Stream from "effect/Stream"
import { type Bit, chunked, cut, type End, firstIndex, number, observe, once, same } from "./laws.ts"

type Bits = ReadonlyArray<Bit>
type Cuts = 0 | 1 | 2 | 3

const isOdd = (value: number) => value % 2 === 1

/** A prefix that ends the stream itself if it got all it wanted, and ends as the input otherwise. */
const prefix = (all: ReadonlyArray<number>, length: number, isComplete: boolean, end: End) => ({
  out: all.slice(0, length),
  end: isComplete ? "done" : end
})

export const byCount = (bits: Bits, cuts: Cuts, end: End) =>
  once(() => {
    const all = number(bits)
    const input = chunked(cut(all, cuts), end)
    for (let n = -1; n <= all.length + 1; n++) {
      const count = Math.max(n, 0)
      same("take", observe(Stream.take(input, n)), prefix(all, count, count <= all.length, end))
      same("drop", observe(Stream.drop(input, n)), { out: all.slice(count), end })
      same(
        "takeRight",
        observe(Stream.takeRight(input, n)),
        count === 0 ? { out: [], end: "done" } : { out: all.slice(-count), end }
      )
      same("dropRight", observe(Stream.dropRight(input, n)), {
        out: all.slice(0, Math.max(all.length - count, 0)),
        end
      })
      same(
        "take after drop",
        observe(Stream.take(Stream.drop(input, 1), n)),
        observe(Stream.drop(Stream.take(input, count === 0 ? 0 : count + 1), 1))
      )
    }
  })

export const byPredicate = (bits: Bits, cuts: Cuts, end: End) =>
  once(() => {
    const all = number(bits)
    const input = chunked(cut(all, cuts), end)
    const odd = firstIndex(all, isOdd)
    const found = odd < all.length
    const succeedOdd = (value: number) => Effect.succeed(isOdd(value))
    const succeedEven = (value: number) => Effect.succeed(!isOdd(value))
    const keepEven = (value: number) => isOdd(value) ? Result.fail(value) : Result.succeed(-value)
    const until = prefix(all, odd + 1, found, end)
    const before = prefix(all, odd, found, end)
    const from = { out: all.slice(odd), end }
    const after = { out: all.slice(odd + 1), end }
    same("takeUntil", observe(Stream.takeUntil(input, isOdd)), until)
    same("takeUntil excludeLast", observe(Stream.takeUntil(input, isOdd, { excludeLast: true })), before)
    same("takeUntilEffect", observe(Stream.takeUntilEffect(input, succeedOdd)), until)
    same(
      "takeUntilEffect excludeLast",
      observe(Stream.takeUntilEffect(input, succeedOdd, { excludeLast: true })),
      before
    )
    same("takeWhile", observe(Stream.takeWhile(input, (value) => !isOdd(value))), before)
    same("takeWhileEffect", observe(Stream.takeWhileEffect(input, succeedEven)), before)
    same("takeWhileFilter", observe(Stream.takeWhileFilter(input, keepEven)), {
      out: before.out.map((value) => -value),
      end: before.end
    })
    same("dropWhile", observe(Stream.dropWhile(input, (value) => !isOdd(value))), from)
    same("dropWhileEffect", observe(Stream.dropWhileEffect(input, succeedEven)), from)
    same("dropWhileFilter", observe(Stream.dropWhileFilter(input, keepEven)), from)
    same("dropUntil", observe(Stream.dropUntil(input, isOdd)), after)
    same("dropUntilEffect", observe(Stream.dropUntilEffect(input, succeedOdd)), after)
    same("filter", observe(Stream.filter(input, isOdd)), { out: all.filter(isOdd), end })
    same("filterEffect", observe(Stream.filterEffect(input, succeedOdd)), { out: all.filter(isOdd), end })
    same("filterMap", observe(Stream.filterMap(input, keepEven)), {
      out: all.filter((value) => !isOdd(value)).map((value) => -value),
      end
    })
  })

export const byIndex = (bits: Bits, cuts: Cuts, end: End) =>
  once(() => {
    const all = number(bits)
    const input = chunked(cut(all, cuts), end)
    for (let at = 0; at <= all.length; at++) {
      const isAt = (_: number, index: number) => index === at
      const isBefore = (_: number, index: number) => index < at
      const isEven = (_: number, index: number) => index % 2 === 0
      const found = at < all.length
      same("takeUntil", observe(Stream.takeUntil(input, isAt)), prefix(all, at + 1, found, end))
      same("takeWhile", observe(Stream.takeWhile(input, isBefore)), prefix(all, at, found, end))
      same("dropWhile", observe(Stream.dropWhile(input, isBefore)), { out: all.slice(at), end })
      same("dropUntil", observe(Stream.dropUntil(input, isAt)), { out: all.slice(at + 1), end })
      same(
        "takeUntilEffect",
        observe(Stream.takeUntilEffect(input, (value, index) => Effect.succeed(isAt(value, index)))),
        prefix(all, at + 1, found, end)
      )
      same(
        "takeWhileEffect",
        observe(Stream.takeWhileEffect(input, (value, index) => Effect.succeed(isBefore(value, index)))),
        prefix(all, at, found, end)
      )
      same(
        "dropWhileEffect",
        observe(Stream.dropWhileEffect(input, (value, index) => Effect.succeed(isBefore(value, index)))),
        { out: all.slice(at), end }
      )
      same(
        "filterEffect",
        observe(Stream.filterEffect(input, (value, index) => Effect.succeed(isEven(value, index)))),
        { out: all.filter(isEven), end }
      )
    }
  })
