// @mutant Order.ts :: O(self, that) === -1) => O(self, that) !== 1)
// @mutant Order.ts :: self === that || O(self, that) > -1 ? self : that) => self === that || O(self, that) > -1 ? that : self)
// @mutant Rational.ts :: self.numerator === that.numerator && self.denominator === that.denominator => self.numerator === that.numerator
// @mutant Duration.ts :: if (self.value._tag === "NegativeInfinity") return -1 => if (self.value._tag === "NegativeInfinity") return 1
import * as BigDecimal from "effect/BigDecimal"
import * as BigInteger from "effect/BigInt"
import * as Bool from "effect/Boolean"
import * as ByteSize from "effect/ByteSize"
import * as DateTime from "effect/DateTime"
import * as Duration from "effect/Duration"
import * as Number from "effect/Number"
import * as Option from "effect/Option"
import * as Rational from "effect/Rational"
import { check } from "../../src/World.ts"

interface Range<A> {
  readonly minimum: A
  readonly maximum: A
}
interface Dual<A, B> {
  (that: A): (self: A) => B
  (self: A, that: A): B
}

/** What every module of ordered values exports. */
interface Ordered<A> {
  readonly Order: (self: A, that: A) => number
  readonly Equivalence: (self: A, that: A) => boolean
  readonly isLessThan: Dual<A, boolean>
  readonly isLessThanOrEqualTo: Dual<A, boolean>
  readonly isGreaterThan: Dual<A, boolean>
  readonly isGreaterThanOrEqualTo: Dual<A, boolean>
  readonly min: Dual<A, A>
  readonly max: Dual<A, A>
  readonly between: {
    (options: Range<A>): (self: A) => boolean
    (self: A, options: Range<A>): boolean
  }
  readonly clamp: {
    (options: Range<A>): (self: A) => A
    (self: A, options: Range<A>): A
  }
}

/** `values` are in their order, and equal ones are in the same list. */
const compares = <A>(name: string, module: Ordered<A>, values: ReadonlyArray<ReadonlyArray<A>>) => {
  const all = values.flatMap((equal, rank) => equal.map((value) => ({ value, rank })))
  return all.map((self) => () => {
    for (const that of all) {
      const pair = `${name} ${self.rank} ${that.rank}`
      const both = <B>(f: Dual<A, B>) => {
        const result = f(self.value, that.value)
        const piped = f(that.value)(self.value)
        check(Object.is(result, piped), `${pair}: both ways to call give the same`)
        return result
      }
      check(module.Order(self.value, that.value) === Math.sign(self.rank - that.rank), `${pair}: Order`)
      check(module.Equivalence(self.value, that.value) === (self.rank === that.rank), `${pair}: Equivalence`)
      check(both(module.isLessThan) === self.rank < that.rank, `${pair}: isLessThan`)
      check(both(module.isLessThanOrEqualTo) === self.rank <= that.rank, `${pair}: isLessThanOrEqualTo`)
      check(both(module.isGreaterThan) === self.rank > that.rank, `${pair}: isGreaterThan`)
      check(both(module.isGreaterThanOrEqualTo) === self.rank >= that.rank, `${pair}: isGreaterThanOrEqualTo`)
      check(Object.is(both(module.min), self.rank <= that.rank ? self.value : that.value), `${pair}: min`)
      check(Object.is(both(module.max), self.rank >= that.rank ? self.value : that.value), `${pair}: max`)
      for (const maximum of all) {
        if (maximum.rank < that.rank) continue
        const range = { minimum: that.value, maximum: maximum.value }
        const isInside = that.rank <= self.rank && self.rank <= maximum.rank
        check(module.between(self.value, range) === isInside, `${pair} ${maximum.rank}: between`)
        check(module.between(range)(self.value) === isInside, `${pair} ${maximum.rank}: between, piped`)
        const clamped = module.clamp(self.value, range)
        const nearest = isInside ? self : self.rank < that.rank ? that : maximum
        check(module.Equivalence(clamped, nearest.value), `${pair} ${maximum.rank}: clamp`)
        check(module.Equivalence(module.clamp(range)(self.value), clamped), `${pair} ${maximum.rank}: clamp, piped`)
      }
    }
  })
}

const two = BigInt(2)
const integers = [
  -(two ** BigInt(64)),
  -BigInt(1),
  BigInt(0),
  BigInt(1),
  two ** BigInt(53),
  two ** BigInt(53) + BigInt(1)
]
const decimal = (text: string) => BigDecimal.fromStringUnsafe(text)
const rational = (n: number, d: number) => Rational.makeUnsafe(BigInt(n), BigInt(d))
const zoned = (millis: number, offset: number) =>
  DateTime.setZone(DateTime.makeUnsafe(millis), DateTime.zoneMakeOffset(offset))

const reduces = <A>(
  name: string,
  reducer: {
    readonly combine: (self: A, that: A) => A
    readonly initialValue: A
    readonly combineAll: (all: Iterable<A>) => A
  },
  operation: (self: A, that: A) => A,
  values: ReadonlyArray<A>
) =>
() => {
  check(Object.is(reducer.combineAll([]), reducer.initialValue), `${name}: nothing gives the first value`)
  for (const a of values) {
    check(Object.is(reducer.combine(reducer.initialValue, a), a), `${name}: the first value changes nothing`)
    for (const b of values) {
      check(Object.is(reducer.combine(a, b), operation(a, b)), `${name}: combines two`)
      for (const c of values) {
        check(Object.is(reducer.combineAll([a, b, c]), operation(operation(a, b), c)), `${name}: from the left`)
      }
    }
  }
}

const naturals = integers.filter((n) => n >= BigInt(0))

const cases: ReadonlyArray<() => void> = [
  ...compares<number>("Number", Number, [
    [-Infinity],
    [-globalThis.Number.MAX_VALUE],
    [-1],
    [-globalThis.Number.MIN_VALUE],
    [0],
    [globalThis.Number.MIN_VALUE],
    [0.1 + 0.2],
    [globalThis.Number.MAX_SAFE_INTEGER],
    [Infinity]
  ]),
  ...compares<bigint>("BigInt", BigInteger, integers.map((n) => [n])),
  ...compares<ByteSize.ByteSize>("ByteSize", ByteSize, naturals.map((n) => [ByteSize.bytes(n)])),
  ...compares<BigDecimal.BigDecimal>("BigDecimal", BigDecimal, [
    [decimal("-1e30")],
    [decimal("-1.5"), BigDecimal.make(BigInt(-1500), 3)],
    [decimal("0"), BigDecimal.make(BigInt(0), 7)],
    [decimal("1e-30")],
    [decimal("1"), BigDecimal.make(BigInt(100), 2)],
    [decimal("1.0000000000000000001")],
    [decimal("1e3"), BigDecimal.make(BigInt(1), -3)]
  ]),
  ...compares<Rational.Rational>("Rational", Rational, [
    [rational(-3, 2), rational(3, -2)],
    [rational(-1, 3)],
    [rational(0, 1), rational(0, -5)],
    [rational(1, 3), rational(2, 6)],
    [rational(1, 2)],
    [rational(1, 1)],
    [rational(globalThis.Number.MAX_SAFE_INTEGER, 1)]
  ]),
  ...compares<Duration.Duration>("Duration", Duration, [
    [Duration.negativeInfinity],
    [Duration.millis(-1), Duration.nanos(BigInt(-1000000))],
    [Duration.nanos(BigInt(-1))],
    [Duration.zero, Duration.nanos(BigInt(0))],
    [Duration.nanos(BigInt(1))],
    [Duration.millis(1.5), Duration.nanos(BigInt(1500000))],
    [Duration.days(1), Duration.hours(24)],
    [Duration.infinity]
  ]),
  ...compares<DateTime.DateTime>("DateTime", DateTime, [
    [DateTime.makeUnsafe(-1)],
    [DateTime.makeUnsafe(0), zoned(0, 3600000)],
    [zoned(1, -3600000), DateTime.makeUnsafe(1)],
    [DateTime.makeUnsafe(8640000000000000)]
  ]),
  () => {
    for (const self of [false, true]) {
      for (const that of [false, true]) {
        check(
          Bool.Order(self, that) === globalThis.Number(self) - globalThis.Number(that),
          "Boolean: false comes first"
        )
        check(Bool.Equivalence(self, that) === (self === that), "Boolean: Equivalence")
      }
    }
  },
  reduces("Boolean.ReducerAnd", Bool.ReducerAnd, (a, b) => a && b, [false, true]),
  reduces("Boolean.ReducerOr", Bool.ReducerOr, (a, b) => a || b, [false, true]),
  reduces("BigInt.ReducerSum", BigInteger.ReducerSum, (a, b) => a + b, integers),
  reduces("BigInt.ReducerMultiply", BigInteger.ReducerMultiply, (a, b) => a * b, integers),
  reduces<bigint>("ByteSize.ReducerSum", ByteSize.ReducerSum as any, (a, b) => a + b, naturals),
  reduces("Number.ReducerSum", Number.ReducerSum, (a, b) => a + b, [-1, 0, 0.1, 0.2, Infinity]),
  reduces("Number.ReducerMultiply", Number.ReducerMultiply, (a, b) => a * b, [-1, 0.1, 0.2, 3, Infinity]),
  reduces("Number.ReducerMax", Number.ReducerMax, (a, b) => Math.max(a, b), [-Infinity, -1, 0, 0.1, Infinity]),
  reduces("Number.ReducerMin", Number.ReducerMin, (a, b) => Math.min(a, b), [-Infinity, -1, 0, 0.1, Infinity]),
  () => {
    for (const a of integers) {
      check(
        BigInteger.increment(a) === a + BigInt(1) && BigInteger.decrement(a) === a - BigInt(1),
        "one more and one less"
      )
      for (const b of integers) {
        check(BigInteger.sum(a, b) === a + b && BigInteger.sum(b)(a) === a + b, "sum")
        check(BigInteger.subtract(a, b) === a - b && BigInteger.subtract(b)(a) === a - b, "subtract")
        check(BigInteger.multiply(a, b) === a * b && BigInteger.multiply(b)(a) === a * b, "multiply")
      }
    }
    for (const a of naturals.map((n) => ByteSize.bytes(n))) {
      check(ByteSize.isByteSize(a) && ByteSize.isZero(a) === (a === ByteSize.zero), "isByteSize and isZero")
      for (const b of naturals.map((n) => ByteSize.bytes(n))) {
        check(ByteSize.CombinerMin.combine(a, b) === ByteSize.min(a, b), "CombinerMin of ByteSize")
        check(ByteSize.CombinerMax.combine(a, b) === ByteSize.max(a, b), "CombinerMax of ByteSize")
        let result: bigint | undefined
        try {
          result = ByteSize.subtractUnsafe(a, b)
        } catch {}
        check(result === Option.getOrUndefined(ByteSize.subtract(a, b)), "subtractUnsafe throws where subtract is none")
      }
    }
  }
]

let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
