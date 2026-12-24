import * as Chunk from "effect/Chunk"

export const same = (actual: Iterable<unknown>, expected: ReadonlyArray<unknown>): boolean =>
  JSON.stringify(Array.from(actual)) === JSON.stringify(expected)

/** The elements of a chunk, without the array that `toReadonlyArray` keeps in place of the tree. */
export const peek = (chunk: Chunk.Chunk<number>): Array<number> =>
  Array.from({ length: Chunk.size(chunk) }, (_, index) => Chunk.getUnsafe(chunk, index))

/** How many concatenations a chunk is made of. */
export const concats = (chunk: any): number =>
  chunk.backing._tag === "IConcat" ? 1 + concats(chunk.backing.left) + concats(chunk.backing.right) : 0

const shape = (chunk: any, name: (element: number) => number): string => {
  const backing = chunk.backing
  switch (backing._tag) {
    case "IEmpty":
      return "-"
    case "ISingleton":
      return `${name(backing.a)}`
    case "IArray":
      return `[${backing.array.map(name)}]${chunk.depth}`
    case "ISlice":
      // The array under a window has elements that no operation on the window reads.
      return `<${backing.offset} ${peek(chunk).map(name)}>`
    default:
      return `(${shape(backing.left, name)} ${shape(backing.right, name)})${chunk.depth}`
  }
}

/** The nodes, with the elements numbered in the order in which they come, since no operation looks at one. */
export const describe = (chunk: Chunk.Chunk<number>, expected: ReadonlyArray<number>): string => {
  const names = new Map<number, number>()
  const name = (element: number) => {
    if (!names.has(element)) names.set(element, names.size)
    return names.get(element)!
  }
  return `${expected.map(name)} ${shape(chunk, name)}`
}
