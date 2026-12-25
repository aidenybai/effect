// @mutant ByteSize.ts :: value !== undefined && value <= maxSafeInteger => value !== undefined
// @mutant ByteSize.ts :: self < that ? Option.none() : Option.some(make(self - that)) => Option.some(make(self - that))
// @mutant ByteSize.ts :: padStart(precision, "0") => padEnd(precision, "0")
// @mutant Bytes.ts :: return self[i] < that[i] ? -1 : 1 => return self[i] < that[i] ? 1 : -1
// @mutant Bytes.ts :: offset += chunks[i].length => offset += 1
import * as Bytes from "effect/Bytes"
import * as ByteSize from "effect/ByteSize"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"
import { forgetLastMatch } from "./Caches.ts"

const Q = BigInt(10) ** BigInt(30)
const amounts: ReadonlyArray<bigint> = [
  BigInt(0),
  BigInt(1),
  BigInt(1023),
  BigInt(1024),
  BigInt(Number.MAX_SAFE_INTEGER),
  BigInt(Number.MAX_SAFE_INTEGER) + BigInt(1),
  Q - BigInt(1),
  Q,
  Q * BigInt(1500)
]
type Amount = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8
const sizes = amounts.map((n) => ByteSize.bytes(n))

const units = ["B", "kB", "MB", "GB", "TB", "PB", "EB", "ZB", "YB", "RB", "QB"].map((symbol, i) =>
  [symbol as ByteSize.Unit, BigInt(1000) ** BigInt(i)] as const
).concat(
  ["KiB", "MiB", "GiB", "TiB", "PiB", "EiB", "ZiB", "YiB"].map((symbol, i) =>
    [symbol as ByteSize.Unit, BigInt(1024) ** BigInt(i + 1)] as const
  )
)

export const readsWhatItWrites = (i: Amount, u: 0 | 1 | 5 | 10 | 11 | 18, precision: 0 | 1 | 20) => {
  const self = sizes[i]
  const [unit, factor] = units[u]
  check(ByteSize.fromStringUnsafe(`${self} B`) === self && ByteSize.toBigInt(self) === self, "every size has a text")
  const text = ByteSize.format(self, { unit, precision } as ByteSize.FormatOptions)
  const [number, symbol] = text.split(" ")
  check(symbol === unit && !/\.\d*0$|\.$/.test(number), "format has the unit, and no zeros at the end")
  const [whole, fraction = ""] = number.split(".")
  const scale = BigInt(10) ** BigInt(fraction.length)
  const error = BigInt(whole + fraction) * factor - self * scale
  const half = BigInt(10) ** BigInt(precision) * BigInt(2) * error
  check(half <= factor * scale && -half < factor * scale, "the nearest number")
  if (error === BigInt(0)) check(ByteSize.fromStringUnsafe(text) === self, "exact texts give the size back")
  const padded = ByteSize.format(self, { unit, precision, trailingZeros: true } as ByteSize.FormatOptions)
  check(padded.split(" ")[0].length === whole.length + (precision === 0 ? 0 : precision + 1), "trailingZeros")
  forgetLastMatch()
}

export const readsEveryUnit = (
  u: 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
) => {
  const [unit, factor] = units[u]
  check(ByteSize.fromStringUnsafe(` 3${unit}\n`) === factor * BigInt(3), "a text with the symbol")
  const quotient = ByteSize.toUnit(ByteSize.bytes(factor * BigInt(3)), unit)
  // Sizes and units above 2 ** 53 are rounded to doubles first
  check(factor > BigInt(2) ** BigInt(50) ? Math.abs(quotient - 3) <= 2 ** -50 : quotient === 3, "toUnit")
  forgetLastMatch()
}

const nameless = [
  "",
  "B",
  "1",
  "-1 B",
  "+1 B",
  "1e3 B",
  "1. B",
  ".5 kB",
  "1 kb",
  "1 KB",
  "1 k B",
  "0x1 B",
  "1.5 B",
  "0.0001 kB",
  "1,5 kB",
  "NaN B",
  "1 constructor"
]

export const rejectsTheRest = () => {
  for (const text of nameless) {
    check(Option.isNone(ByteSize.fromString(text)), `isn't a size: ${text}`)
  }
  for (const n of [-1, 0.5, NaN, Infinity, Number.MAX_SAFE_INTEGER + 1, BigInt(-1)]) {
    check(Option.isNone(ByteSize.fromInput(n)), `isn't a number of bytes: ${n}`)
    check(Option.isNone(ByteSize.times(sizes[1], n)) && Option.isNone(ByteSize.divide(sizes[1], n)), "or a factor")
  }
  check(Option.isNone(ByteSize.divide(sizes[1], 0)), "0 divides nothing")
  check(ByteSize.kilobytes(-0) === BigInt(0) && ByteSize.bytes(-0) === BigInt(0), "-0 is 0")
  for (const make of [() => ByteSize.kilobytes(1e13), () => ByteSize.kibibytes(2 ** 43)]) {
    check(Option.isNone(Option.liftThrowable(make)()), "a number has to give a safe integer")
  }
  check(ByteSize.kilobytes(4.35) === BigInt(4350) && ByteSize.kilobytes(1e-3) === BigInt(1), "decimals are exact")
  forgetLastMatch()
}

export const calculatesExactly = (i: Amount, j: Amount, factor: 1 | 3 | 1000) => {
  const [x, y] = [sizes[i], sizes[j]]
  check(ByteSize.sum(x, y) === amounts[i] + amounts[j], "sum")
  check(Option.getOrThrow(ByteSize.subtract(ByteSize.sum(x, y), y)) === x, "subtract undoes sum")
  check(Option.isNone(ByteSize.subtract(x, y)) === amounts[i] < amounts[j], "no negative sizes")
  const product = Option.getOrThrow(ByteSize.times(x, factor))
  check(Option.getOrThrow(ByteSize.divide(product, factor)) === x, "divide undoes times")
  const quotient = Option.getOrThrow(ByteSize.divide(x, factor))
  const rest = amounts[i] - quotient * BigInt(factor)
  check(rest >= BigInt(0) && rest < BigInt(factor), "divide rounds down")
  check(ByteSize.Order(x, y) === (i < j ? -1 : i > j ? 1 : 0) && ByteSize.equals(x, y) === (i === j), "Order")
  check(ByteSize.min(x, y) === sizes[Math.min(i, j)] && ByteSize.max(x, y) === sizes[Math.max(i, j)], "min and max")
  check(Option.isSome(ByteSize.toNumber(x)) === i < 5, "toNumber is exact")
}

const chunks = [[], [0], [255], [0, 0], [0, 1], [1], [127, 128]].map((bytes) => new Uint8Array(bytes))
type Chunk = 0 | 1 | 2 | 3 | 4 | 5 | 6
const list = (bytes: Uint8Array) => Array.from(bytes).join()

/** The order of lists with an order for the elements, which OrdersProofs.tla has proofs for. */
export const bytesAreLists = (i: Chunk, j: Chunk, k: Chunk) => {
  const [x, y, z] = [chunks[i], chunks[j], chunks[k]]
  const { concat, Equivalence, Order } = Bytes
  check(Equivalence(x, y) === (list(x) === list(y)) && Equivalence(x, y) === (Order(x, y) === 0), "Equivalence")
  check(Order(x, y) === -Order(y, x) + 0, "the order is antisymmetric")
  if (x.length > 0 && y.length > 0 && x[0] !== y[0]) check(Order(x, y) < 0 === x[0] < y[0], "bytes are unsigned")
  check(!(Order(x, y) <= 0 && Order(y, z) <= 0) || Order(x, z) <= 0, "and transitive")
  check(Order(concat([z, x]), concat([z, y])) === Order(x, y), "a common prefix changes nothing")
  check(Order(x, concat([x, y])) === (y.length === 0 ? 0 : -1), "a prefix comes first")
  const joined = concat([x, y, z])
  check(list(joined) === [...x, ...y, ...z].join(), "concat keeps every byte")
  check(Equivalence(concat([concat([x, y]), z]), joined) && Equivalence(concat([x, new Uint8Array()]), x), "monoid")
  joined.fill(9)
  concat([x]).fill(9)
  check(!x.includes(9) && !y.includes(9), "and shares no memory")
}
