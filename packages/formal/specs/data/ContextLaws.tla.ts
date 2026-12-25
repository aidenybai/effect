// @mutant Context.ts :: if (value !== notFound) return Option.some(value as any) => if (value !== notFound && value !== undefined) return Option.some(value as any)
// @mutant Context.ts :: const copy = { key: node.key, value: node.value, parent: replaced } => const copy = { key: node.key, value: node.value, parent: target.parent }
// @mutant Context.ts :: if (!keep.has(key)) map.delete(key) => if (keep.has(key)) map.delete(key)
// @mutant Context.ts :: entries.set(key, value)) => entries.has(key) || entries.set(key, value))
// @mutant Context.ts :: maxDepth! >= 0 ? maxDepth! : 8 => maxDepth! >= 0 ? maxDepth! : 9
// @mutant Context.ts :: return (ref as any)[defaultValueCacheKey] = ref.defaultValue() => return ref.defaultValue()
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as Option from "effect/Option"
import { check, World } from "../../src/World.ts"

type Entries = ReadonlyArray<readonly [string, unknown]>
type Any = Context.Context<never>

const A = Context.Service<number>("a")
const B = Context.Service<number>("b")
const C = Context.Service<number>("c")
const D = Context.Service<number>("d")
const keys = [A, B, C, D]

const entries = (self: Any): Entries => [...self.mapUnsafe]
const isSame = (self: Entries, that: Entries) =>
  self.length === that.length && self.every(([key, value], i) => key === that[i][0] && value === that[i][1])

/** A step on a context, and the same step on the map that the docs describe. */
interface Step {
  readonly run: (self: Any) => Any
  readonly expect: (map: Map<string, unknown>) => void
}
const adds = (key: Context.Key<number, number>, value: number): Step => ({
  run: (self) => Context.add(self, key, value) as Any,
  expect: (map) => map.set(key.key, value)
})
const steps: ReadonlyArray<Step> = [
  adds(A, 1),
  adds(B, 2),
  adds(C, 3),
  adds(A, 4),
  {
    run: (self) => Context.omit(A)(self) as Any,
    expect: (map) => map.delete("a")
  },
  {
    run: (self) => Context.pick(C, A)(self) as Any,
    expect: (map) => ["b", "d"].forEach((key) => map.delete(key))
  },
  {
    run: (self) => Context.merge(self, Context.make(D, 5).pipe(Context.add(B, 6))) as Any,
    expect: (map) => map.set("d", 5).set("b", 6)
  },
  {
    run: (self) => {
      for (let i = 0; i < 8; i++) Context.getOption(self, A)
      return self
    },
    expect: () => {}
  }
]

const isRight = (self: Any, expected: Entries) => {
  const content = new Map(expected)
  for (const key of keys) {
    const service = Context.getOption(self, key)
    check(Option.isSome(service) === content.has(key.key), "getOption finds a service that is there")
    check(Option.getOrUndefined(service) === content.get(key.key), "and gives the last one")
  }
  check(isSame(entries(self), expected), "the services are in the order of the map")
}

/** Every context holds what the map holds, in its order, and later steps don't change it. */
const isAMap = (first: Step, second: Step, maxDepth: number) => () => {
  const map = new Map<string, unknown>([["a", 0]])
  const start: Any = Context.makeUnsafe<never>(new Map(map), { maxDepth })
  const before: Array<readonly [Any, Entries]> = [[start, [...map]]]
  let context = start
  for (const step of [first, second]) {
    context = step.run(context)
    step.expect(map)
    before.push([context, [...map]])
  }
  for (const third of steps) {
    const after = new Map(map)
    third.expect(after)
    isRight(third.run(context), [...after])
  }
  for (const [self, expected] of before) isRight(self, expected)
  const copy = Context.makeUnsafe<never>(new Map([...map].reverse()))
  check(Equal.equals(context, copy) && Hash.hash(context) === Hash.hash(copy), "equal by content alone")
}

const throws = (f: () => unknown): unknown => {
  try {
    f()
  } catch (error) {
    return error
  }
}

const nothing = Context.Service<number | undefined>("ContextLaws/Undefined")
let defaults = 0
const Reference = Context.Reference<{ readonly n: number }>("ContextLaws/Reference", {
  defaultValue: () => ({ n: ++defaults })
})

const reads = () => {
  const context = Context.make(A, 1)
  const missing = context as Context.Context<any>
  check(Context.get(context, A) === 1 && Context.get(A)(context) === 1, "get")
  check(Context.getUnsafe(missing, A) === 1 && Context.getUnsafe(A)(missing) === 1, "getUnsafe")
  check(Context.getOrElse(missing, B, () => 7) === 7 && Context.getOrElse(A, () => 7)(missing) === 1, "getOrElse")
  check(Context.getOrUndefined(missing, B) === undefined && Context.getOrUndefined(A)(missing) === 1, "getOrUndefined")
  check(Context.getOrUndefinedUnsafe(missing, "a") === 1, "getOrUndefinedUnsafe")
  // tla-ts can't tell the frames of a stack
  const { stackTraceLimit } = Error
  Error.stackTraceLimit = 0
  const error = throws(() => Context.getUnsafe(missing, B))
  Error.stackTraceLimit = stackTraceLimit
  check(Context.isServiceNotFoundError(error) && error.key === "b", "a missing service throws an error with its key")
  check(!Context.isServiceNotFoundError(new Error("Service not found: b")), "isServiceNotFoundError")
  const withNothing = Context.make(nothing, undefined)
  check(Option.isSome(Context.getOption(withNothing, nothing)), "undefined is a service")
  check(Context.getOrElse(withNothing, nothing, () => 7) === undefined, "that getOrElse finds")
  check(throws(() => Context.getUnsafe(withNothing, nothing)) === undefined, "and get too")
}

const references = () => {
  const empty = Context.empty()
  check(defaults === 0, "a default isn't computed before it's read")
  const service = Context.get(empty, Reference)
  check(defaults === 1 && service.n === 1, "the first read computes it")
  const again = [
    Context.getUnsafe(empty, Reference),
    Context.getReferenceUnsafe(empty, Reference),
    Context.getOrElse(empty, Reference, () => undefined),
    Option.getOrUndefined(Context.getOption(empty, Reference)),
    Context.get(Context.make(A, 1), Reference)
  ]
  check(again.every((other) => other === service) && defaults === 1, "every other read gives the same one")
  check(Context.getOrUndefined(empty, Reference) === undefined, "getOrUndefined doesn't look at defaults")
  const own = { n: 9 }
  const context = Context.add(empty, Reference, own)
  check(Context.get(context, Reference) === own, "a service hides the default")
  check(Context.getReferenceUnsafe(context, Reference) === own, "for getReferenceUnsafe too")
  let shared = { n: 10 }
  const Shared = Context.shareDefaultValue(
    Context.Reference<{ readonly n: number }>("ContextLaws/Shared", { defaultValue: () => ({ n: 11 }) }),
    () => shared
  )
  check(Context.get(empty, Shared) === shared, "shareDefaultValue decides the default")
  shared = { n: 12 }
  check(Context.get(empty, Shared) === shared && Shared.defaultValue().n === 11, "and asks each time")
}

const merges = () => {
  const some: ReadonlyArray<Any> = [
    Context.empty(),
    Context.make(A, 1) as Any,
    Context.make(B, 2).pipe(Context.add(A, 3)) as Any,
    Context.makeUnsafe(new Map([["c", 4], ["b", 5]]), { maxDepth: 1 })
  ]
  for (const a of some) {
    check(Context.merge(a, Context.empty()) === a && Context.merge(Context.empty(), a) === a, "empty changes nothing")
    for (const b of some) {
      const expected = [...new Map([...entries(a), ...entries(b)])]
      check(isSame(entries(Context.merge(a, b)), expected), "merge: the second one wins")
      check(isSame(entries(Context.merge(b)(a)), expected), "merge, piped")
      check(isSame(entries(Context.mergeAll(a, b)), expected), "mergeAll is merge")
      for (const c of some) {
        const all = entries(Context.mergeAll(a, b, c))
        check(isSame(all, entries(Context.merge(Context.merge(a, b), c))), "mergeAll from the left")
        check(isSame(all, entries(Context.merge(a, Context.merge(b, c)))), "merge is associative")
      }
    }
  }
}

/** Counts how many services can be added before the context is flat again. */
const limits = () => {
  const limitOf = (maxDepth?: number) => {
    let context: Any = Context.makeUnsafe(new Map(), maxDepth === undefined ? undefined : { maxDepth })
    for (let i = 0; i < 12; i++) {
      context = Context.addUnsafe(context, `key ${i}`, i)
      if ((context as unknown as { depth: number }).depth === 0) return i
    }
  }
  check([0, 1, 5, 8].every((maxDepth) => limitOf(maxDepth) === maxDepth), "maxDepth is the limit")
  check([undefined, NaN, -1, 1.5, Infinity].every((maxDepth) => limitOf(maxDepth) === 8), "8 for an invalid one")
}

const members = () => {
  check(Context.isContext(Context.empty()) && !Context.isContext({}) && !Context.isContext(null), "isContext")
  check(Context.isKey(A) && Context.isKey(Reference) && !Context.isKey({ key: "a" }), "isKey")
  check(Context.isReference(Reference) && !Context.isReference(A), "isReference")
  check(
    isSame(entries(Context.addOrOmit(Context.make(A, 1), B, Option.some(2))), [["a", 1], ["b", 2]]),
    "addOrOmit adds"
  )
  check(entries(Context.addOrOmit(A, Option.none())(Context.make(A, 1))).length === 0, "addOrOmit omits")
  check(entries(Context.pick()(Context.make(A, 1))).length === 0, "pick of nothing")
  check(isSame(entries(Context.pick(A)(Context.make(A, 1).pipe(Context.add(B, 2)))), [["a", 1]]), "pick of one")
  check(!Equal.equals(Context.make(A, 1), Context.make(A, 2)), "another service isn't equal")
  check(!Equal.equals(Context.make(A, 1), Context.make(B, 1)), "another key isn't equal")
  check(A.of(3) === 3 && isSame(entries(A.context(3) as Any), [["a", 3]]), "of and context")
  class Named extends Context.Service<Named, { readonly n: number }>()("ContextLaws/Named") {}
  const world = new World()
  const own = { n: 1 }
  const provide = <X, E, R>(effect: Effect.Effect<X, E, R>) =>
    world.sync(Effect.provideService(effect, Named, own) as Effect.Effect<X>)
  check(Named.key === "ContextLaws/Named" && provide(Named) === own, "a key is an effect that gives its service")
  check(provide(Named.use(({ n }) => Effect.succeed(n + 1))) === 2, "use")
  check(provide(Named.useSync(({ n }) => n + 2)) === 3, "useSync")
  check(world.sync(Reference) === Context.get(Context.empty(), Reference), "a reference gives its default")
}

const cases: ReadonlyArray<() => void> = [
  reads,
  references,
  merges,
  limits,
  members,
  ...steps.flatMap((first) => steps.flatMap((second) => [0, 1, 2].map((maxDepth) => isAMap(first, second, maxDepth))))
]
let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
