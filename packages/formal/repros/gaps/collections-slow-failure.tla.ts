// `tla -strictThrows collections-slow-failure.tla.ts` takes 30 s to report that law(3) throws. It should take the
// 3 s of the same file without the throw. Without the parameter, the same failure takes 3 s too.
import * as HashMap from "effect/HashMap"

const key = { id: 0 }
let count = 0
export const flip = () => {
  count = 1 - count
}

export const law = (value: 0 | 1 | 2 | 3) => {
  let map = HashMap.empty<object, number>()
  for (let index = 0; index < 300; index++) map = HashMap.set(map, key, index)
  if (value === 3) throw new Error("fails")
}
