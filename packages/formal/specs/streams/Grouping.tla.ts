// @mutant Stream.ts :: skip = Math.max(0, skip - length) => skip = 0
// @mutant Stream.ts :: if (chunk.length === 0 && arr.length === target) => if (arr.length === target)
// The operators that build groups give the same groups for every way to cut the input into chunks.
// A failure comes behind the group that was not full yet.
import * as Effect from "effect/Effect"
import * as Sink from "effect/Sink"
import * as Stream from "effect/Stream"
import {
  adjacent,
  type Bit,
  chunked,
  cut,
  type End,
  grouped,
  number,
  observe,
  once,
  same,
  sliding,
  split
} from "./laws.ts"

type Bits = ReadonlyArray<Bit>
type Cuts = 0 | 1 | 2 | 3

const isOdd = (value: number) => value % 2 === 1

export const bySize = (length: 0 | 1 | 2 | 3 | 4 | 5, cuts: number, end: End) =>
  once(() => {
    // Every chunking once: the other numbers repeat one of them.
    if (cuts < 0 || cuts >= 2 ** Math.max(length - 1, 0)) return
    const all = Array.from({ length }, (_, index) => index)
    const input = chunked(cut(all, cuts), end)
    for (const size of [1, 2, 3]) {
      const groups = { out: grouped(all, size), end }
      same("grouped", observe(Stream.grouped(input, size)), groups)
      same("rechunk", observe(Stream.chunks(Stream.rechunk(input, size))), groups)
      same("rechunk keeps elements", observe(Stream.rechunk(input, size)), { out: all, end })
      same("sliding", observe(Stream.sliding(input, size)), { out: sliding(all, size, 1), end })
      for (const step of [1, 2, 3, 4]) {
        same(`slidingSize ${size} ${step}`, observe(Stream.slidingSize(input, size, step)), {
          out: sliding(all, size, step),
          end
        })
      }
    }
  })

export const byKey = (bits: Bits, cuts: Cuts, end: End) =>
  once(() => {
    const all = number(bits)
    const input = chunked(cut(all, cuts), end)
    same("split", observe(Stream.split(input, isOdd)), { out: split(all, isOdd), end })
    same("groupAdjacentBy", observe(Stream.groupAdjacentBy(input, isOdd)), { out: adjacent(all, isOdd), end })
    // The sink that meets the end or the failure still gives its result, which is empty here if the
    // one before it took the last element.
    same("transduce with take", observe(Stream.transduce(input, Sink.take<number>(2))), {
      out: all.length % 2 === 0 ? [...grouped(all, 2), []] : grouped(all, 2),
      end
    })
    // Each group of takeUntil ends with its odd element.
    const groups: Array<Array<number>> = []
    let group: Array<number> = []
    for (const value of all) {
      group.push(value)
      if (!isOdd(value)) continue
      groups.push(group)
      group = []
    }
    same("transduce with takeUntil", observe(Stream.transduce(input, Sink.takeUntil(isOdd))), {
      out: [...groups, group],
      end
    })
    same(
      "transduce with takeUntilEffect",
      observe(Stream.transduce(input, Sink.takeUntilEffect((value: number) => Effect.succeed(isOdd(value))))),
      { out: [...groups, group], end }
    )
  })
