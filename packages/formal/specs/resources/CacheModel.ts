import * as Effect from "effect/Effect"
import type * as Option from "effect/Option"
import { check, World } from "../../src/World.ts"
import { run, show } from "./laws.ts"

type Key = "a" | "b"

/** The operations that Cache and ScopedCache share. */
export interface Operations {
  readonly get: (key: Key) => Effect.Effect<number, string>
  readonly getOption: (key: Key) => Effect.Effect<Option.Option<number>, string>
  readonly getSuccess: (key: Key) => Effect.Effect<Option.Option<number>>
  readonly set: (key: Key, value: number) => Effect.Effect<void>
  readonly has: (key: Key) => Effect.Effect<boolean>
  readonly invalidate: (key: Key) => Effect.Effect<void>
  readonly invalidateWhen: (key: Key, predicate: (value: number) => boolean) => Effect.Effect<boolean>
  readonly refresh: (key: Key) => Effect.Effect<number, string>
  readonly invalidateAll: Effect.Effect<void>
  readonly size: Effect.Effect<number>
  readonly keys: Effect.Effect<Iterable<Key>>
  readonly values: Effect.Effect<Iterable<number>>
  readonly entries: Effect.Effect<Iterable<readonly [Key, number]>>
}

interface Entry {
  readonly value: number
  readonly isFailure: boolean
  readonly until: number
}

const keys: ReadonlyArray<Key> = ["a", "b"]

/** A success stays for 10 ms and a failure for 5. */
export const timeToLive = (exit: { readonly _tag: "Success" | "Failure" }) => exit._tag === "Success" ? 10 : 5

/**
 * Does `steps` operations on a real cache of two keys and on a plain object
 * that says what it must hold. The lookups of `a` succeed and those of `b` fail.
 */
export const makeCacheModel = (options: {
  readonly steps: number
  readonly make: (world: World, lookup: (key: Key) => Effect.Effect<number, string>) => Operations
}) => {
  const world = new World()
  let lookups = 0
  let steps = 0
  let entries: { a: Entry | undefined; b: Entry | undefined } = { a: undefined, b: undefined }
  const cache = options.make(world, (key) =>
    Effect.suspend(() => {
      lookups++
      return key === "a" ? Effect.succeed(lookups) : Effect.fail(`${lookups}`)
    }))

  const put = (key: Key, entry: Entry | undefined) => {
    entries = { ...entries, [key]: entry }
  }
  const live = (key: Key) => {
    const entry = entries[key]
    return entry !== undefined && entry.until > world.now ? entry : undefined
  }
  const showEntry = (entry: Entry) => entry.isFailure ? `Fail(${entry.value})` : `${entry.value}`
  const expect = (name: string, effect: Effect.Effect<unknown, unknown>, expected: string) => {
    const actual = show(run(world, effect))
    check(actual === expected, `${name} gives ${actual} instead of ${expected}`)
  }
  const list = (effect: Effect.Effect<Iterable<unknown>>) =>
    Effect.map(effect, (items) => Array.from(items).sort().join(" "))

  /** Everything that reads the cache agrees with the plain object, and starts no lookup. */
  const observe = () => {
    const before = lookups
    const found = keys.filter((key) => live(key) !== undefined)
    const successes = found.filter((key) => !live(key)!.isFailure)
    const size = run(world, cache.size)
    check(size._tag === "Success" && size.value >= found.length && size.value <= 2, "the size is wrong")
    for (const key of keys) {
      const entry = live(key)
      expect("has", cache.has(key), String(entry !== undefined))
      expect(
        "getSuccess",
        Effect.map(cache.getSuccess(key), (option) => option._tag === "Some" ? option.value : "none"),
        entry === undefined || entry.isFailure ? "none" : showEntry(entry)
      )
      expect(
        "getOption",
        Effect.map(cache.getOption(key), (option) => option._tag === "Some" ? option.value : "none"),
        entry === undefined ? "none" : showEntry(entry)
      )
    }
    expect("keys", list(cache.keys), found.join(" "))
    expect("values", list(cache.values), successes.map((key) => showEntry(live(key)!)).sort().join(" "))
    expect(
      "entries",
      list(Effect.map(cache.entries, (items) => Array.from(items, ([key, value]) => `${key}=${value}`))),
      successes.map((key) => `${key}=${showEntry(live(key)!)}`).join(" ")
    )
    expect("size", cache.size, String(found.length))
    check(lookups === before, "a read started a lookup")
  }

  const step = (operation: () => void) => {
    if (steps === options.steps) return
    steps++
    operation()
    observe()
  }
  const lookUp = (key: Key) => {
    put(key, {
      value: lookups + 1,
      isFailure: key === "b",
      until: world.now + timeToLive({ _tag: key === "b" ? "Failure" : "Success" })
    })
    return entries[key]!
  }

  return {
    world,
    /** The values that the cache holds, or held until they expired. */
    held: () => keys.flatMap((key) => live(key)?.value ?? []),
    isDone: () => steps === options.steps,
    get: (key: Key) => step(() => expect("get", cache.get(key), showEntry(live(key) ?? lookUp(key)))),
    refresh: (key: Key) => step(() => expect("refresh", cache.refresh(key), showEntry(lookUp(key)))),
    set: (key: Key) =>
      step(() => {
        put(key, { value: 100, isFailure: false, until: world.now + 10 })
        expect("set", cache.set(key, 100), "undefined")
      }),
    invalidate: (key: Key) =>
      step(() => {
        put(key, undefined)
        expect("invalidate", cache.invalidate(key), "undefined")
      }),
    /** Only a value that was set matches. */
    invalidateWhen: (key: Key) =>
      step(() => {
        const matches = live(key)?.value === 100
        if (matches) put(key, undefined)
        expect("invalidateWhen", cache.invalidateWhen(key, (value) => value === 100), String(matches))
      }),
    invalidateAll: () =>
      step(() => {
        entries = { a: undefined, b: undefined }
        expect("invalidateAll", cache.invalidateAll, "undefined")
      }),
    pass: () =>
      step(() => {
        world.now += 5
      })
  }
}
