// @mutant Chunk.ts :: right: take(self.right, n - self.left.length) => right: self.right
// @mutant Chunk.ts :: offset: self.backing.offset + n, => offset: n,
import * as Chunk from "effect/Chunk"
import { check } from "../../src/World.ts"
import { concats, describe, peek, same } from "./chunkSupport.ts"

/** Every element of a chunk is another number, so an element in the wrong place shows. */
type Count = 1 | 2 | 3

const MaxLength = 4

let chunk = Chunk.empty<number>()
let expected: Array<number> = []

const fresh = () => {
  const unused = [0, 1, 2, 3, 4, 5].filter((element) => !expected.includes(element))
  return [unused[0], unused[1]]
}

/** Operations go on from trees of up to two concatenations, and ChunkLaws.tla.ts takes larger ones. */
const isLarge = () => concats(chunk) > 2

/** The chunk that an operation leaves behind keeps its elements. */
const become = (next: Chunk.Chunk<number>, elements: Array<number>) => {
  check(same(peek(chunk), expected), "an operation leaves its input as it is")
  chunk = next
  expected = elements
}

export const append = () => {
  if (isLarge() || expected.length === MaxLength) return
  const [element] = fresh()
  become(Chunk.append(chunk, element), [...expected, element])
}

export const prepend = () => {
  if (isLarge() || expected.length === MaxLength) return
  const [element] = fresh()
  become(Chunk.prepend(chunk, element), [element, ...expected])
}

export const appendArray = () => {
  if (isLarge() || expected.length + 2 > MaxLength) return
  const elements = fresh()
  become(Chunk.appendAll(chunk, Chunk.fromIterable(elements)), [...expected, ...elements])
}

export const take = (count: Count) => {
  if (isLarge()) return
  become(Chunk.take(chunk, count), expected.slice(0, count))
}

export const drop = (count: Count) => {
  if (isLarge()) return
  become(Chunk.drop(chunk, count), expected.slice(count))
}

export const reverse = () => {
  if (isLarge()) return
  become(Chunk.reverse(chunk), expected.toReversed())
}

/** Reading a chunk replaces its nodes by an array, which the chunks that hold it may not notice. */
export const flatten = (part: "all" | "left" | "right") => {
  if (isLarge()) return
  const node = part === "all" ? chunk : chunk[part]
  const elements = peek(node)
  check(same(Chunk.toReadonlyArray(node), elements), "toReadonlyArray has the elements in order")
}

export const holdsWhatWasWritten = () => same(peek(chunk), expected) && Chunk.size(chunk) === expected.length

/** @view */
export const view = () => describe(chunk, expected)

/** The model has 0 and 1 for elements, so every second number stands for one of them. */
const abstract = () => peek(chunk).map((element) => element % 2)

/** @refines ./Chunk.tla */
export const refinesChunk = () => ({ chunks: [abstract(), []] })
