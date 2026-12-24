// @mutant ByteSize.ts :: if (rounded >= base * scale) index++ => if (rounded > base * scale) index++
// @mutant ByteSize.ts :: const rounded = (value * scale * BigInt(2) + unit.factor) / (unit.factor * BigInt(2)) => const rounded = value * scale / unit.factor
// @mutant ByteSize.ts :: numerator % scale === bigint0 ? numerator / scale : undefined => numerator / scale
import * as ByteSize from "effect/ByteSize"
import * as Option from "effect/Option"

type Base = 1000 | 1024
type Call =
  | { readonly op: "none" }
  | { readonly op: "format"; readonly size: number; readonly base: Base; readonly precision: number }
  | {
    readonly op: "scale"
    readonly digits: number
    readonly places: number
    readonly base: Base
    readonly unit: number
  }

const sizes = [
  1,
  5,
  999,
  1000,
  1001,
  1023,
  1024,
  1025,
  1535,
  1536,
  1537,
  999499,
  999500,
  999994,
  999995,
  1000000,
  1023487,
  1023488,
  1048570,
  1048571,
  1048575,
  1048576,
  1050000
]
const bases = [1000, 1024] as const

const calls: ReadonlyArray<Call> = [
  { op: "none" },
  ...sizes.flatMap((size) =>
    bases.flatMap((base) => [0, 1, 2, 3].map((precision): Call => ({ op: "format", size, base, precision })))
  ),
  ...[0, 1, 5, 15, 25, 125, 1999].flatMap((digits) =>
    [0, 1, 2, 3, 4].flatMap((places) =>
      bases.flatMap((base) => [0, 1, 2].map((unit): Call => ({ op: "scale", digits, places, base, unit })))
    )
  )
]

const symbols = { 1000: ["B", "kB", "MB"], 1024: ["B", "KiB", "MiB"] } as const
const constructors = {
  1000: [ByteSize.bytes, ByteSize.kilobytes, ByteSize.megabytes],
  1024: [ByteSize.bytes, ByteSize.kibibytes, ByteSize.mebibytes]
} as const

const sizeOf = (make: () => ByteSize.ByteSize) =>
  Option.match(Option.liftThrowable(make)(), {
    onNone: () => ({ none: true }),
    onSome: (size) => ({ size: Number(size) })
  })

const run = (call: Call) => {
  switch (call.op) {
    case "none":
      return { none: true }
    case "format": {
      const system = call.base === 1000 ? "decimal" : "binary"
      const text = ByteSize.format(ByteSize.bytes(call.size), {
        system,
        precision: call.precision,
        trailingZeros: true
      })
      const [number, symbol] = text.split(" ")
      const fraction = number.split(".")[1] ?? ""
      return {
        unit: fraction.length === call.precision ? symbols[call.base].indexOf(symbol as "B") : -1,
        number: Number(number.replace(".", ""))
      }
    }
    case "scale": {
      const decimal = String(call.digits).padStart(call.places + 1, "0")
      const point = decimal.length - call.places
      const quantity = call.places === 0 ? decimal : `${decimal.slice(0, point)}.${decimal.slice(point)}`
      const fromText = sizeOf(() => ByteSize.fromStringUnsafe(`${quantity} ${symbols[call.base][call.unit]}`))
      const fromNumber = sizeOf(() => constructors[call.base][call.unit](Number(quantity)))
      return JSON.stringify(fromText) === JSON.stringify(fromNumber) ? fromText : { fromText, fromNumber }
    }
  }
}

let count = 0

/** Makes the next call. */
export const next = () => {
  if (count < calls.length - 1) count++
}

/** @refines ./Sizes.tla */
export const refinesSizes = () => ({ call: calls[count], answer: run(calls[count]) })
