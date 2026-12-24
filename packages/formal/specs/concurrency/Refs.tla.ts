// Every operation of the refs, in both call styles, answers and leaves what
// Refs.tla says. A function matters only by what it does to the value that the
// ref holds, so `f` takes any value `a` to any `b`, and checks that it gets `a`.
// @mutant Ref.ts :: export const makeUnsafe = <A>(value: A): Ref<A> => export const makeUnsafe = <A>(value: A, _ = value = 0 as A): Ref<A>
// @mutant SynchronizedRef.ts :: return Effect.succeed(option.value) => return Effect.succeed(value)
// @mutant SubscriptionRef.ts :: const newValue = update(self.value) => const newValue = self.value
import * as Effect from "effect/Effect"
import * as Option from "effect/Option"
import * as Ref from "effect/Ref"
import * as Stream from "effect/Stream"
import * as SubscriptionRef from "effect/SubscriptionRef"
import * as SynchronizedRef from "effect/SynchronizedRef"
import { check, World } from "../../src/World.ts"

type Value = 0 | 1 | 2
type Outcome = readonly [answer: unknown, value: unknown]
type Operation<R> = (ref: R) => Effect.Effect<unknown>

const world = new World()
let hasRun = false
let failure = ""

/**
 * Runs one case. Every fiber is a new state, so a case runs once. An invariant
 * reports the failure, because tla-ts takes minutes to report a throw here
 * (`repros/gaps/runtime-slow-failure.tla.ts`).
 */
const runCase = (run: () => void) => {
  if (hasRun) return
  hasRun = true
  try {
    run()
  } catch (error) {
    failure = String(error)
  }
}

export const agrees = () => failure === ""

/** An answer of type `void`, which can be anything: `Ref.set` answers its MutableRef. */
const nothing = Symbol.for("nothing")

/** What each operation answers and leaves. */
const outcomes = (a: Value, b: Value, isSome: boolean): Record<string, Outcome> => {
  const next = isSome ? b : a
  return {
    get: [a, a],
    set: [nothing, b],
    getAndSet: [a, b],
    setAndGet: [b, b],
    modify: ["answer", b],
    update: [nothing, b],
    getAndUpdate: [a, b],
    updateAndGet: [b, b],
    modifySome: ["answer", next],
    updateSome: [nothing, next],
    getAndUpdateSome: [a, next],
    updateSomeAndGet: [next, next]
  }
}

const functions = (a: Value, b: Value, isSome: boolean) => {
  const f = (value: number): number => {
    check(value === a, "gets the current value")
    return b
  }
  const some = (value: number): Option.Option<number> => isSome ? Option.some(f(value)) : Option.none()
  return {
    f,
    some,
    modify: (value: number) => ["answer", f(value)] as const,
    modifySome: (value: number) => ["answer", some(value)] as const
  }
}

const compare = <R>(
  operations: Record<string, Operation<R>>,
  outcomes: Record<string, Outcome>,
  make: () => R,
  getUnsafe: (ref: R) => number
) => {
  for (const [name, operation] of Object.entries(operations)) {
    const ref = make()
    const answer = world.sync(operation(ref))
    const [expected, left] = outcomes[name.replace("Effect", "").replace("Last", "")]
    check(expected === nothing || answer === expected, `${name} answers ${String(answer)}, not ${String(expected)}`)
    check(getUnsafe(ref) === left, `${name} leaves ${getUnsafe(ref)}, not ${String(left)}`)
  }
}

export const callRef = (a: Value, b: Value, isSome: boolean) =>
  runCase(() => {
    const { f, modify, modifySome, some } = functions(a, b, isSome)
    compare<Ref.Ref<number>>(
      {
        get: Ref.get,
        set: (ref) => Ref.set(ref, b),
        setLast: Ref.set<number>(b),
        getAndSet: (ref) => Ref.getAndSet(ref, b),
        setAndGet: (ref) => Ref.setAndGet(ref, b),
        modify: (ref) => Ref.modify(ref, modify),
        modifyLast: Ref.modify(modify),
        update: (ref) => Ref.update(ref, f),
        getAndUpdate: (ref) => Ref.getAndUpdate(ref, f),
        updateAndGet: (ref) => Ref.updateAndGet(ref, f),
        modifySome: (ref) => Ref.modifySome(ref, modifySome),
        updateSome: (ref) => Ref.updateSome(ref, some),
        updateSomeLast: Ref.updateSome(some),
        getAndUpdateSome: (ref) => Ref.getAndUpdateSome(ref, some),
        updateSomeAndGet: (ref) => Ref.updateSomeAndGet(ref, some)
      },
      outcomes(a, b, isSome),
      () => Ref.makeUnsafe<number>(a),
      Ref.getUnsafe
    )
  })

export const callSynchronizedRef = (a: Value, b: Value, isSome: boolean) =>
  runCase(() => {
    const { f, modify, modifySome, some } = functions(a, b, isSome)
    const later = <A, B>(f: (value: A) => B) => (value: A) => Effect.sync(() => f(value))
    compare<SynchronizedRef.SynchronizedRef<number>>(
      {
        get: SynchronizedRef.get,
        set: (ref) => SynchronizedRef.set(ref, b),
        getAndSet: (ref) => SynchronizedRef.getAndSet(ref, b),
        setAndGet: (ref) => SynchronizedRef.setAndGet(ref, b),
        modify: (ref) => SynchronizedRef.modify(ref, modify),
        modifyEffect: (ref) => SynchronizedRef.modifyEffect(ref, later(modify)),
        update: (ref) => SynchronizedRef.update(ref, f),
        updateEffect: (ref) => SynchronizedRef.updateEffect(ref, later(f)),
        updateEffectLast: SynchronizedRef.updateEffect(later(f)),
        getAndUpdate: (ref) => SynchronizedRef.getAndUpdate(ref, f),
        getAndUpdateEffect: (ref) => SynchronizedRef.getAndUpdateEffect(ref, later(f)),
        updateAndGet: (ref) => SynchronizedRef.updateAndGet(ref, f),
        updateAndGetEffect: (ref) => SynchronizedRef.updateAndGetEffect(ref, later(f)),
        modifySome: (ref) => SynchronizedRef.modifySome(ref, modifySome),
        modifySomeEffect: (ref) => SynchronizedRef.modifySomeEffect(ref, later(modifySome)),
        updateSome: (ref) => SynchronizedRef.updateSome(ref, some),
        updateSomeEffect: (ref) => SynchronizedRef.updateSomeEffect(ref, later(some)),
        getAndUpdateSome: (ref) => SynchronizedRef.getAndUpdateSome(ref, some),
        getAndUpdateSomeEffect: (ref) => SynchronizedRef.getAndUpdateSomeEffect(ref, later(some)),
        updateSomeAndGet: (ref) => SynchronizedRef.updateSomeAndGet(ref, some),
        updateSomeAndGetEffect: (ref) => SynchronizedRef.updateSomeAndGetEffect(ref, later(some))
      },
      outcomes(a, b, isSome),
      () => SynchronizedRef.makeUnsafe<number>(a),
      SynchronizedRef.getUnsafe
    )
  })

export const callSubscriptionRef = (a: Value, b: Value, isSome: boolean) =>
  runCase(() => {
    const { f, modify, modifySome, some } = functions(a, b, isSome)
    const later = <A, B>(f: (value: A) => B) => (value: A) => Effect.sync(() => f(value))
    /** Whether a subscriber gets every change, and nothing when there is none. */
    const publishes =
      (operation: Operation<SubscriptionRef.SubscriptionRef<number>>, isChange: boolean) =>
      (ref: SubscriptionRef.SubscriptionRef<number>) =>
        Effect.suspend(() => {
          const seen: Array<number> = []
          const fiber = world.fork(Stream.runForEach(SubscriptionRef.changes(ref), (value) =>
            Effect.sync(() => {
              seen.push(value)
            })))
          return Effect.map(operation(ref), (answer) => {
            fiber.interruptUnsafe()
            check(seen.join() === (isChange ? [a, b] : [a]).join(), `publishes ${seen.join()}`)
            return answer
          })
        })
    compare<SubscriptionRef.SubscriptionRef<number>>(
      {
        get: publishes(SubscriptionRef.get, false),
        set: publishes((ref) => SubscriptionRef.set(ref, b), true),
        getAndSet: publishes((ref) => SubscriptionRef.getAndSet(ref, b), true),
        setAndGet: publishes((ref) => SubscriptionRef.setAndGet(ref, b), true),
        modify: publishes((ref) => SubscriptionRef.modify(ref, modify), true),
        modifyEffect: publishes((ref) => SubscriptionRef.modifyEffect(ref, later(modify)), true),
        update: publishes((ref) => SubscriptionRef.update(ref, f), true),
        updateEffect: publishes((ref) => SubscriptionRef.updateEffect(ref, later(f)), true),
        getAndUpdate: publishes((ref) => SubscriptionRef.getAndUpdate(ref, f), true),
        getAndUpdateEffect: publishes((ref) => SubscriptionRef.getAndUpdateEffect(ref, later(f)), true),
        updateAndGet: publishes((ref) => SubscriptionRef.updateAndGet(ref, f), true),
        updateAndGetEffect: publishes((ref) => SubscriptionRef.updateAndGetEffect(ref, later(f)), true),
        modifySome: publishes((ref) => SubscriptionRef.modifySome(ref, modifySome), isSome),
        modifySomeEffect: publishes((ref) => SubscriptionRef.modifySomeEffect(ref, later(modifySome)), isSome),
        updateSome: publishes((ref) => SubscriptionRef.updateSome(ref, some), isSome),
        updateSomeEffect: publishes((ref) => SubscriptionRef.updateSomeEffect(ref, later(some)), isSome),
        getAndUpdateSome: publishes((ref) => SubscriptionRef.getAndUpdateSome(ref, some), isSome),
        getAndUpdateSomeEffect: publishes((ref) => SubscriptionRef.getAndUpdateSomeEffect(ref, later(some)), isSome),
        updateSomeAndGet: publishes((ref) => SubscriptionRef.updateSomeAndGet(ref, some), isSome),
        updateSomeAndGetEffect: publishes((ref) => SubscriptionRef.updateSomeAndGetEffect(ref, later(some)), isSome)
      },
      outcomes(a, b, isSome),
      () => world.sync(SubscriptionRef.make<number>(a)),
      SubscriptionRef.getUnsafe
    )
  })
