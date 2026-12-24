// @mutant Sink.ts :: [...end[1], ...leftover] : leftover] => [...end[1], ...leftover] : undefined]
// @mutant Stream.ts :: stream = concat(fromArray(leftover), stream) => stream = concat(stream, fromArray(leftover))
// A sink reads the same elements for every way to cut the input into chunks: its result comes from
// a prefix of the input, and exactly the elements behind that prefix are left for the next reader.
import * as Effect from "effect/Effect"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import * as Sink from "effect/Sink"
import * as Stream from "effect/Stream"
import { type Bit, chunked, cut, type End, firstIndex, number, observe, once, same } from "./laws.ts"

type Bits = ReadonlyArray<Bit>
type Cuts = 0 | 1 | 2 | 3

const isOdd = (value: number) => value % 2 === 1

const isEven = (value: number) => value % 2 === 0

/** The result of the sink, the elements it left, and how the rest of the input ended. */
const peel = (input: Stream.Stream<number, string>, sink: Sink.Sink<unknown, number, number, string>) =>
  Effect.runSync(Effect.scoped(Effect.match(Stream.peel(input, sink), {
    onSuccess: ([result, rest]) => ({ result, rest: observe(rest) }),
    onFailure: (error) => ({ result: "failed", rest: { out: [], end: error } })
  })))

/**
 * Checks a sink that stops by itself behind `consumed` elements, or that reads
 * everything when there are fewer.
 */
const reads = (
  name: string,
  input: Stream.Stream<number, string>,
  all: ReadonlyArray<number>,
  end: End,
  sink: Sink.Sink<unknown, number, number, string>,
  consumed: number,
  result: unknown
) => {
  const isEarly = consumed <= all.length
  same(
    name,
    peel(input, sink),
    !isEarly && end === "boom"
      ? { result: "failed", rest: { out: [], end } }
      : { result, rest: { out: all.slice(consumed), end: isEarly ? end : "done" } }
  )
}

export const counted = (bits: Bits, cuts: Cuts, end: End) =>
  once(() => {
    const all = number(bits)
    const input = chunked(cut(all, cuts), end)
    const sum = (values: ReadonlyArray<number>) => values.reduce((left, right) => left + right, 0)
    for (let n = 0; n <= all.length + 1; n++) {
      const taken = all.slice(0, n)
      reads("take", input, all, end, Sink.take<number>(n), n, taken)
      reads(
        "foldUntil",
        input,
        all,
        end,
        Sink.foldUntil(() => 0, n, (total, value: number) => Effect.succeed(total + value)),
        n,
        sum(taken)
      )
      reads(
        "flatMap",
        input,
        all,
        end,
        Sink.flatMap(Sink.take<number>(1), (first) => Sink.map(Sink.take<number>(n), (second) => [first, second])),
        n + 1,
        [all.slice(0, 1), all.slice(1, n + 1)]
      )
    }
    const never = all.length + 1
    reads("collect", input, all, end, Sink.collect<number>(), never, all)
    reads("count", input, all, end, Sink.count, never, all.length)
    reads("sum", input, all, end, Sink.sum, never, sum(all))
    reads("last", input, all, end, Sink.map(Sink.last<number>(), Option.getOrNull), never, all[all.length - 1] ?? null)
    reads("head", input, all, end, Sink.map(Sink.head<number>(), Option.getOrNull), 1, all[0] ?? null)
    reads(
      "reduce",
      input,
      all,
      end,
      Sink.reduce(() => "", (state, value: number) => `${state}${value}`),
      never,
      all.join("")
    )
  })

export const searching = (bits: Bits, cuts: Cuts, end: End) =>
  once(() => {
    const all = number(bits)
    const input = chunked(cut(all, cuts), end)
    const odd = firstIndex(all, isOdd)
    const before = all.slice(0, odd)
    const until = all.slice(0, odd + 1)
    const succeedOdd = (value: number) => Effect.succeed(isOdd(value))
    const succeedEven = (value: number) => Effect.succeed(isEven(value))
    const check = (name: string, sink: Sink.Sink<unknown, number, number, string>, result: unknown) =>
      reads(name, input, all, end, sink, odd + 1, result)
    check("takeUntil", Sink.takeUntil(isOdd), until)
    check("takeUntilEffect", Sink.takeUntilEffect(succeedOdd), until)
    // The docs say that these also consume the first element they reject.
    check("takeWhile", Sink.takeWhile(isEven), before)
    check("takeWhileEffect", Sink.takeWhileEffect(succeedEven), before)
    check(
      "takeWhileFilter",
      Sink.takeWhileFilter((value: number) => isEven(value) ? Result.succeed(value + 1) : Result.fail(value)),
      before.map((value) => value + 1)
    )
    check("find", Sink.map(Sink.find(isOdd), Option.getOrNull), all[odd] ?? null)
    check("findEffect", Sink.map(Sink.findEffect(succeedOdd), Option.getOrNull), all[odd] ?? null)
    check("some", Sink.some(isOdd), odd < all.length)
    check("every", Sink.every(isEven), odd === all.length)
    check(
      "fold",
      Sink.fold(
        () => "",
        (state) => !isOdd(Number(state.slice(-1))),
        (state, value: number) => Effect.succeed(`${state}${value}`)
      ),
      until.join("")
    )
  })
