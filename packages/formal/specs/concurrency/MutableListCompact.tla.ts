// A bucket that is almost used up is copied, which a long list does after 1024 elements.
// @mutant MutableList.ts :: array: head.array.slice(head.offset), => array: head.array.slice(head.offset + 1),
import * as MutableList from "effect/MutableList"
import { check } from "../../src/World.ts"

const upTo = (first: number, size: number): Array<number> => Array.from({ length: size }, (_, index) => first + index)

export const compacts = (rest: 0 | 1 | 2) => {
  const long = MutableList.make<number>()
  for (let index = 0; index < 1024 + rest; index++) MutableList.append(long, index)
  check(MutableList.takeN(long, 1023).length === 1023, "takes 1023")
  check(MutableList.take(long) === 1023, "takes the next one")
  MutableList.append(long, -1)
  check(MutableList.toArray(long).join() === [...upTo(1024, rest), -1].join(), "keeps the rest")
  check(long.length === rest + 1 && long.head!.array.length <= 3, "forgets the slots")
}
