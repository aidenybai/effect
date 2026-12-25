// @mutant TxChunk.ts :: Chunk.take(Chunk.drop(current, start), end - start) => Chunk.take(Chunk.drop(current, start), end)
// @mutant TxChunk.ts :: yield* appendAll(self, otherChunk) => yield* prependAll(self, otherChunk)
// @mutant TxRef.ts :: const [returnValue, next] = f(current.value) => const [next, returnValue] = f(current.value) as any
import * as Chunk from "effect/Chunk"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as TxChunk from "effect/TxChunk"
import * as TxRef from "effect/TxRef"
import { check, World } from "../../src/World.ts"

type Length = 0 | 1 | 2 | 3
type Count = -1 | 0 | 1 | 2 | 3 | 4

const world = new World()
const show = (value: unknown) => JSON.stringify(Chunk.isChunk(value) ? Chunk.toReadonlyArray(value) : value)
const same = (name: string, found: Effect.Effect<unknown>, expected: unknown) => {
  const value = show(world.sync(found))
  check(value === show(expected), `${name}: ${value} instead of ${show(expected)}`)
}

/** Applies `change` twice, first in a transaction that fails: that one changes nothing. */
const changes = (
  name: string,
  before: ReadonlyArray<number>,
  change: (chunk: TxChunk.TxChunk<number>) => Effect.Effect<unknown>,
  after: ReadonlyArray<number>,
  answer: unknown = undefined
) => {
  const chunk = world.sync(TxChunk.fromIterable(before))
  const failed = world.syncExit(Effect.tx(Effect.andThen(change(chunk), Effect.fail("no"))))
  check(Exit.isFailure(failed), "fails")
  same(`${name} in a transaction that fails`, TxChunk.get(chunk), before)
  same(name, change(chunk), answer)
  same(name, TxChunk.get(chunk), after)
}

const elements = (length: number, from = 1) => Array.from({ length }, (_, index) => from + index)

/** A negative start or an end before the start isn't documented, so `slice` gets neither. */
export const cuts = (length: Length, n: Count, m: 0 | 1 | 2 | 3 | 4) => {
  const all = elements(length)
  const count = Math.max(0, n)
  changes("take", all, (chunk) => TxChunk.take(chunk, n), all.slice(0, count))
  changes("drop", all, (chunk) => TxChunk.drop(chunk, n), all.slice(count))
  if (0 <= n && n <= m) changes("slice", all, (chunk) => TxChunk.slice(chunk, n, m), all.slice(n, m))
}

export const joins = (length: Length, otherLength: Length) => {
  const all = elements(length)
  const more = elements(otherLength, 10)
  const other = world.sync(TxChunk.make(Chunk.fromIterable(more)))
  changes("appendAll", all, (chunk) => TxChunk.appendAll(chunk, Chunk.fromIterable(more)), [...all, ...more])
  changes("prependAll", all, (chunk) => TxChunk.prependAll(chunk, Chunk.fromIterable(more)), [...more, ...all])
  changes("concat", all, (chunk) => TxChunk.concat(chunk, other), [...all, ...more])
  same("concat leaves the other chunk", TxChunk.get(other), more)
  changes("concat with itself", all, (chunk) => TxChunk.concat(chunk, chunk), [...all, ...all])
  changes("set", all, (chunk) => TxChunk.set(chunk, Chunk.fromIterable(more)), more)
}

export const changesElements = (length: Length) => {
  const all = elements(length)
  const isOdd = (element: number) => element % 2 === 1
  changes("append", all, (chunk) => TxChunk.append(chunk, 9), [...all, 9])
  changes("prepend", all, (chunk) => TxChunk.prepend(chunk, 9), [9, ...all])
  changes("map", all, (chunk) => TxChunk.map(chunk, (element) => 2 * element), all.map((element) => 2 * element))
  changes("filter", all, (chunk) => TxChunk.filter(chunk, isOdd), all.filter(isOdd))
  changes("update", all, (chunk) => TxChunk.update(chunk, Chunk.reverse), all.slice().reverse())
  changes("modify", all, (chunk) => TxChunk.modify(chunk, (now) => [Chunk.size(now), Chunk.empty()]), [], length)
  changes("size", all, TxChunk.size, all, length)
  changes("isEmpty", all, TxChunk.isEmpty, all, length === 0)
  changes("isNonEmpty", all, TxChunk.isNonEmpty, all, length > 0)
}

/** `TxRef` as a `Ref`: alone, and with several operations in one transaction. */
export const refs = (first: 0 | 1 | 2, second: 0 | 1 | 2) => {
  const ref = world.sync(TxRef.make(first as number))
  same("get", TxRef.get(ref), first)
  same("set", TxRef.set(ref, second), undefined)
  same("set", TxRef.get(ref), second)
  same("update", TxRef.update(ref, (value) => value + 1), undefined)
  same("modify", TxRef.modify(ref, (value) => [`was ${value}`, first]), `was ${second + 1}`)
  same("modify", TxRef.get(ref), first)
  const reads = Effect.tx(Effect.gen(function*() {
    yield* TxRef.set(ref, second)
    const own = yield* TxRef.get(ref)
    yield* TxRef.update(ref, (value) => value + 1)
    return [own, yield* TxRef.get(ref), ref.value]
  }))
  same("a transaction reads its own writes, which nobody else sees", reads, [second, second + 1, first])
  same("the commit", TxRef.get(ref), second + 1)
}

/** Each law makes its own values, and the ids of fibers that it uses up don't matter to the others. @view */
export const oneState = () => 0
