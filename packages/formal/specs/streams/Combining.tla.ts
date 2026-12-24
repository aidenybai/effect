// @mutant Stream.ts :: rightArray = Arr.isReadonlyArrayNonEmpty(leftoverRight) ? leftoverRight : undefined => rightArray = undefined
// @mutant Stream.ts :: if (side && leftDone) continue => if (side && leftDone) return yield* Cause.done()
// Two streams that are combined element by element give the same result for every way to cut each
// of them into chunks. The left one ends or fails.
import * as Effect from "effect/Effect"
import * as Stream from "effect/Stream"
import { chunked, cut, type End, observe, once, same } from "./laws.ts"

/** A number for each chunking of up to 3 elements. */
type Side = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7

const side = (number: Side, first: number): Array<Array<number>> => {
  const [length, cuts] = [[0, 0], [1, 0], [2, 0], [2, 1], [3, 0], [3, 1], [3, 2], [3, 3]][number]
  return cut(Array.from({ length }, (_, index) => first + index), cuts)
}

export const combining = (leftSide: Side, rightSide: Side, end: End) =>
  once(() => {
    const leftChunks = side(leftSide, 0)
    const rightChunks = side(rightSide, 10)
    const left = leftChunks.flat()
    const right = rightChunks.flat()
    const self = chunked(leftChunks, end)
    const that = chunked(rightChunks, "done")

    const pairs = left.slice(0, right.length).map((value, index) => [value, right[index]])
    const zipped = observe(Stream.zip(self, that))
    same("zip", zipped.out, pairs)
    // When both sides are used up at once, either end may win.
    if (left.length !== right.length) same("zip end", zipped.end, left.length < right.length ? end : "done")
    same("zipLeft", observe(Stream.zipLeft(self, that)).out, pairs.map(([value]) => value))
    same("zipRight", observe(Stream.zipRight(self, that)).out, pairs.map(([, value]) => value))

    same("cross", observe(Stream.cross(self, that)), {
      out: left.flatMap((value) => right.map((other) => [value, other])),
      end
    })

    const alternate: Array<number> = []
    for (let index = 0; index < 3; index++) {
      alternate.push(...left.slice(index, index + 1))
      // A failure of the left side comes in its turn, before the next one of the right side.
      if (end === "boom" && index >= left.length) break
      alternate.push(...right.slice(index, index + 1))
    }
    same("interleave", observe(Stream.interleave(self, that)), { out: alternate, end })
    same(
      "interleaveWith",
      observe(Stream.interleaveWith(self, that, Stream.fromArrays([false, true], [true, false]))).out,
      end === "boom" && left.length < 2
        ? [...right.slice(0, 1), ...left]
        : [...right.slice(0, 1), ...left.slice(0, 2), ...right.slice(1, 2)]
    )

    same("concat", observe(Stream.concat(that, self)), { out: [...right, ...left], end })
    same("flatMap to chunks", observe(Stream.flatMap(self, () => that)), {
      out: left.flatMap(() => right),
      end
    })
    // Pulls the right side only behind an even element of the left side.
    const combined: Array<number> = []
    let used = 0
    for (const value of left) {
      combined.push(value)
      if (value % 2 === 1) continue
      if (used === right.length) break
      combined.push(right[used++])
    }
    const isShort = left.filter((value) => value % 2 === 0).length > right.length
    same(
      "combine",
      observe(
        // The type of combine keeps the end signal of the pulls among the errors.
        Stream.combine(self, that, () => false, (isRight, pullLeft, pullRight) =>
          Effect.map(
            isRight ? pullRight : pullLeft,
            (value) => [value, !isRight && value % 2 === 0] as const
          )) as Stream.Stream<number, string>
      ),
      { out: combined, end: isShort ? "done" : end }
    )
  })
