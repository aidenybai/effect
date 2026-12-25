// @mutant crypto/SecureRandom.ts :: if (value < limit) return minInt + (value - => return minInt + (value -
// @mutant crypto/SecureRandom.ts :: if (count === 1) return minInt + 0 => if (count === 1) return minInt
// @mutant crypto/SecureRandom.ts :: for (let i = buffer.length - 1; i >= 1; i--) => for (let i = buffer.length - 1; i >= 2; i--)
// @mutant crypto/SecureRandom.ts :: (halfOpen ? 0 : 1) => (halfOpen ? 1 : 1)
import * as SecureRandom from "effect/crypto/SecureRandom"
import * as Exit from "effect/Exit"
import { World } from "../../src/World.ts"
import { check, getProblem } from "./Problems.ts"

const world = new World()

const range = 2 ** 53

/** Seven bytes that the generator reads as `value`, with noise in the bits that it ignores. */
const toDraw = (value: number) => {
  const bytes = new Uint8Array(7)
  let rest = value
  for (let i = 6; i >= 0; i--) {
    bytes[i] = rest % 256
    rest = Math.floor(rest / 256)
  }
  bytes[0] |= 0xe0
  return bytes
}

const run = (values: ReadonlyArray<number>, min: number, max: number, halfOpen: boolean) => {
  let used = 0
  const random = SecureRandom.make(() => toDraw(values[used++]))
  return { result: world.syncExit(random.intBetween(min, max, { halfOpen })), used }
}

/** Each number has the draws from `edge * size` on, and the same number of them. The rest is drawn again. */
export const isUniform = (
  min: -2 | 0 | 5,
  count: 2 | 3 | 5 | 6 | 7 | 8,
  halfOpen: boolean,
  edge: 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7
) => {
  if (edge >= count) return
  const max = min + count - (halfOpen ? 0 : 1)
  const size = Math.floor(range / count)
  for (const value of [edge * size, (edge + 1) * size - 1]) {
    const { result, used } = run([value], min, max, halfOpen)
    check(Exit.isSuccess(result) && result.value === min + edge && used === 1, `${value} of ${count}`)
  }
  if (size * count === range) return
  const { result, used } = run([size * count, range - 1, edge * size], min, max, halfOpen)
  check(Exit.isSuccess(result) && result.value === min + edge && used === 3, `${count} takes a biased draw`)
}

/** The bounds, here in halves, round into the range, and an empty range dies. */
export const roundsBounds = (
  halfMin: -3 | -1 | 0 | 1 | 2,
  halfMax: -2 | -1 | 0 | 1 | 2 | 3,
  halfOpen: boolean,
  isLast: boolean
) => {
  const [min, max] = [halfMin / 2, halfMax / 2]
  const value = isLast ? 9007199254740990 : 0
  const first = Math.ceil(min)
  const last = Math.floor(max) - (halfOpen ? 1 : 0)
  const { result } = run([value, 0], min, max, halfOpen)
  check(Exit.isSuccess(result) === first <= last, `${min} to ${max}`)
  if (Exit.isFailure(result)) return
  check(
    result.value >= first && result.value <= last && !Object.is(result.value, -0),
    `${min} to ${max}: ${result.value}`
  )
}

/** Every order of three elements belongs to one pair of draws, so all are as likely. */
export const shufflesFairly = () => {
  const orders = new Set<string>()
  for (const third of [0, 1, 2]) {
    for (const second of [0, 1]) {
      const values = [third * Math.floor(range / 3), second * (range / 2)]
      let used = 0
      const input = ["a", "b", "c"]
      const order = world.sync(SecureRandom.make(() => toDraw(values[used++])).shuffle(input))
      check([...order].sort().join("") === "abc" && input.join("") === "abc", `not a shuffle: ${order}`)
      orders.add(order.join(""))
    }
  }
  check(orders.size === 6, `only ${orders.size} orders`)
}

/** The sizes that `randomBytes` takes. */
export const checksSize = (kind: "negative" | "zero" | "half" | "three") => {
  const size = { negative: -1, zero: 0, half: 0.5, three: 3 }[kind]
  const result = world.syncExit(SecureRandom.make((length) => new Uint8Array(length)).randomBytes(size))
  check(Exit.isSuccess(result) === (size === 0 || size === 3), `size ${size}`)
}

/** The laws share no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => getProblem()

export const isRight = () => getProblem() === ""
