// @mutant Stream.ts :: state = f(state, arr[index]) => state = f(seed, arr[index])
// @mutant Stream.ts :: acc.prev = Option.some(current) => acc.prev = acc.current
// The operators that change elements one by one, with a state or an index, don't notice how the
// input is cut into chunks, and pass its failure on behind everything they made of the elements.
import * as Effect from "effect/Effect"
import * as Option from "effect/Option"
import * as Stream from "effect/Stream"
import { type Bit, chunked, cut, type End, number, observe, once, same, scan } from "./laws.ts"

type Bits = ReadonlyArray<Bit>
type Cuts = 0 | 1 | 2 | 3

const append = (state: string, value: number) => `${state}${value}`

const show = (option: Option.Option<number>) => Option.getOrElse(option, () => -1)

export const mapping = (bits: Bits, cuts: Cuts, end: End) =>
  once(() => {
    const all = number(bits)
    const input = chunked(cut(all, cuts), end)
    const indexed = { out: all.map((value, index) => [value, index]), end }
    same("map", observe(Stream.map(input, (value, index) => [value, index])), indexed)
    same("mapEffect", observe(Stream.mapEffect(input, (value, index) => Effect.succeed([value, index]))), indexed)
    same("zipWithIndex", observe(Stream.zipWithIndex(input)), indexed)
    same("map identity", observe(Stream.map(input, (value) => value)), observe(input))
    same(
      "map composition",
      observe(Stream.map(Stream.map(input, (value) => value + 1), (value) => value * 2)),
      observe(Stream.map(input, (value) => (value + 1) * 2))
    )
    const tapped: Array<number> = []
    same("tap", observe(Stream.tap(input, (value) => Effect.sync(() => tapped.push(value)))), { out: all, end })
    same("tap order", tapped, all)
    same("collect", observe(Stream.collect(input)), end === "done" ? { out: [all], end } : { out: [], end })
  })

export const folding = (bits: Bits, cuts: Cuts, end: End) =>
  once(() => {
    const all = number(bits)
    const input = chunked(cut(all, cuts), end)
    const states = scan(all, "", append)
    const total = states[states.length - 1]
    same("scan", observe(Stream.scan(input, () => "", append)), { out: states, end })
    same(
      "scanEffect",
      observe(Stream.scanEffect(input, () => "", (state, value) => Effect.succeed(append(state, value)))),
      { out: states, end }
    )
    // The values of an element may be none, one or two, so chunks shrink and grow.
    const step = (state: string, value: number): [string, Array<string>] => [
      append(state, value),
      value % 2 === 1 ? [] : [state, `${value}`]
    ]
    const emitted = all.flatMap((value, index) => step(states[index], value)[1])
    const halted = { out: [...emitted, total], end }
    same("mapAccum", observe(Stream.mapAccum(input, () => "", step, { onHalt: (state) => [state] })), halted)
    same(
      "mapAccumEffect",
      observe(Stream.mapAccumEffect(input, () => "", (state, value) => Effect.succeed(step(state, value)), {
        onHalt: (state) => [state]
      })),
      halted
    )
    same("mapAccum without onHalt", observe(Stream.mapAccum(input, () => "", step)), { out: emitted, end })
  })

export const neighbours = (bits: Bits, cuts: Cuts, end: End) =>
  once(() => {
    const all = number(bits)
    const input = chunked(cut(all, cuts), end)
    const before = (index: number) => index > 0 ? all[index - 1] : -1
    const after = (index: number) => index < all.length - 1 ? all[index + 1] : -1
    same(
      "zipWithPrevious",
      observe(Stream.map(Stream.zipWithPrevious(input), ([left, value]) => [show(left), value])),
      {
        out: all.map((value, index) => [before(index), value]),
        end
      }
    )
    same("zipWithNext", observe(Stream.map(Stream.zipWithNext(input), ([value, right]) => [value, show(right)])), {
      out: all.map((value, index) => [value, after(index)]),
      end
    })
    same(
      "zipWithPreviousAndNext",
      observe(
        Stream.map(Stream.zipWithPreviousAndNext(input), ([left, value, right]) => [show(left), value, show(right)])
      ),
      { out: all.map((value, index) => [before(index), value, after(index)]), end }
    )
    const equal = (value: number, last: number) => value % 2 === last % 2
    const changed = all.filter((value, index) => index === 0 || !equal(value, all[index - 1]))
    same("changesWith", observe(Stream.changesWith(input, equal)), { out: changed, end })
    same(
      "changesWithEffect",
      observe(Stream.changesWithEffect(input, (value, last) => Effect.succeed(equal(value, last)))),
      { out: changed, end }
    )
    same("changes", observe(Stream.changes(Stream.map(input, (value) => value % 2))), {
      out: changed.map((value) => value % 2),
      end
    })
    same("intersperse", observe(Stream.intersperse(input, -1)), {
      out: all.flatMap((value, index) => index === 0 ? [value] : [-1, value]),
      end
    })
  })

export const monad = (bits: Bits, cuts: Cuts, end: End) =>
  once(() => {
    const all = number(bits)
    const input = chunked(cut(all, cuts), end)
    // Zero, one or two chunks for each element.
    const twice = (value: number) =>
      value % 2 === 0 ? Stream.fromArrays([value, value + 10], [value + 20]) : Stream.make(value).pipe(Stream.drop(1))
    const thrice = (value: number) => Stream.fromArrays([value], [-value - 1])
    const list = (value: number) => value % 2 === 0 ? [value, value + 10, value + 20] : []
    same("flatMap", observe(Stream.flatMap(input, twice)), { out: all.flatMap(list), end })
    same("left identity", observe(Stream.flatMap(Stream.succeed(2), twice)), observe(twice(2)))
    same("right identity", observe(Stream.flatMap(input, Stream.succeed)), observe(input))
    same(
      "associativity",
      observe(Stream.flatMap(Stream.flatMap(input, twice), thrice)),
      observe(Stream.flatMap(input, (value) => Stream.flatMap(twice(value), thrice)))
    )
    same("prepend", observe(Stream.prepend(input, [7, 8])), { out: [7, 8, ...all], end })
    same("orElseIfEmpty", observe(Stream.orElseIfEmpty(input, () => Stream.succeed(9))), {
      out: all.length === 0 && end === "done" ? [9] : all,
      end
    })
    same("catch", observe(Stream.catch(input, () => Stream.fromArrays([7], [8]))), {
      out: end === "done" ? all : [...all, 7, 8],
      end: "done"
    })
    same("concat after a failure", observe(Stream.concat(input, Stream.fromArrays([7], [8]))), {
      out: end === "done" ? [...all, 7, 8] : all,
      end
    })
  })
