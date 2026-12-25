// @mutant Layer.ts :: Context.merge(that, self) => Context.merge(self, that)
// @mutant Layer.ts :: self.build(makeMemoMapUnsafe(), scope) => self.build(_, scope)
// @mutant Layer.ts :: if (!memoMapObserve(entry, scope)) return build(this, scope) => memoMapObserve(entry, scope)
// @mutant Layer.ts :: Context.mergeAll(...(context as any)) => (context as any)[0]
// @mutant Layer.ts :: if (this.fresh?.has(layer)) return undefined => if (false) return undefined
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Layer from "effect/Layer"
import * as Scope from "effect/Scope"
import { check, World } from "../../src/World.ts"

// Laws of the layer combinators, for layers that are built at once.
const A = Context.Service<string>("A")
const B = Context.Service<string>("B")

type Outcome = "succeeds" | "fails" | "dies"

/** Fibers count up, so a second law would start in a new state for ever. */
let hasRun = false
const isFirst = () => {
  if (hasRun) return false
  return hasRun = true
}

const run = <X, E>(effect: Effect.Effect<X, E>): Exit.Exit<X, E> => {
  const exit = new World().fork(effect).pollUnsafe()
  if (exit === undefined) throw new Error("the effect has to end without a pause")
  return exit
}

/** A layer that writes what happens to it to `log`. */
const make = (log: Array<string>, key: typeof A, value: string, outcome: Outcome = "succeeds") =>
  Layer.effect(
    key,
    Effect.andThen(
      Effect.acquireRelease(
        Effect.sync(() => {
          log.push(`+${value}`)
          return value
        }),
        () => Effect.sync(() => log.push(`-${value}`))
      ),
      outcome === "succeeds" ? Effect.succeed(value) : outcome === "fails" ? Effect.fail(value) : Effect.die(value)
    )
  )

/** Builds the layer, reads its services, closes its scope and returns both the services and the log. */
const observe = (log: Array<string>, layer: Layer.Layer<string, string>): string => {
  const exit = run(Effect.scoped(Effect.map(Layer.build(layer), (context) => {
    log.push("ready")
    return `${Context.getOrUndefined(context, A)} ${Context.getOrUndefined(context, B)}`
  })))
  const result = exit._tag === "Success" ? exit.value : exit.cause.reasons.map((reason) => reason._tag).join()
  return `${result}: ${log.join(" ")}`
}

const same = (actual: string, expected: string) => check(actual === expected, `${actual} instead of ${expected}`)

/** `merge` gives both services, and `mergeAll` of one layer twice builds it once. */
export const merges = (twice: boolean) => {
  if (!isFirst()) return
  const log: Array<string> = []
  const a = make(log, A, "a")
  same(
    observe(log, twice ? Layer.mergeAll(a, a) : Layer.merge(a, make(log, B, "b"))),
    twice ? "a undefined: +a ready -a" : "a b: +a +b ready -b -a"
  )
}

/** The later layer of a merge wins, and both are built. */
export const mergesToTheRight = () => {
  if (!isFirst()) return
  const log: Array<string> = []
  same(observe(log, Layer.merge(make(log, A, "first"), make(log, A, "second"))).split(":")[0], "second undefined")
}

/** `provide` hides the services it provides and `provideMerge` keeps them. The layer that uses them wins. */
export const provides = (merged: boolean, overrides: boolean) => {
  if (!isFirst()) return
  const log: Array<string> = []
  const dependency = make(log, A, "dependency")
  const layer = Layer.effect(overrides ? A : B, Effect.map(A, (value) => `uses ${value}`))
  const actual = observe(
    log,
    merged ? Layer.provideMerge(layer, dependency) : Layer.provide(layer, dependency)
  )
  const services = overrides
    ? "uses dependency undefined"
    : `${merged ? "dependency" : "undefined"} uses dependency`
  same(actual, `${services}: +dependency ready -dependency`)
}

/** `fresh` builds its own copy, also when the layer is built already. */
export const freshBuildsAgain = (both: boolean) => {
  if (!isFirst()) return
  const log: Array<string> = []
  const layer = make(log, A, "a")
  const fresh = Layer.fresh(layer)
  observe(log, Layer.merge(both ? fresh : layer, fresh))
  same(String(log.filter((event) => event === "+a").length), "2")
  same(String(log.filter((event) => event === "-a").length), "2")
}

/** A layer that fails or dies releases what it and its dependencies opened, and isn't ready. */
export const releasesAfterFailure = (outcome: "fails" | "dies", recovers: boolean) => {
  if (!isFirst()) return
  const log: Array<string> = []
  const failing = Layer.provide(make(log, B, "b", outcome), make(log, A, "a"))
  const layer = recovers ? Layer.catch(failing, () => make(log, A, "fallback")) : failing
  same(
    observe(log, layer),
    recovers && outcome === "fails"
      ? "fallback undefined: +a +b -b -a +fallback ready -fallback"
      : `${outcome === "fails" ? "Fail" : "Die"}: +a +b -b -a`
  )
}

/** A forked memo map shares the layers of its parent, except the fresh ones, and keeps its own to itself. */
export const forksMemoMaps = (isFresh: boolean, builtInParent: boolean) => {
  if (!isFirst()) return
  const log: Array<string> = []
  const layer = make(log, A, "a")
  const parent = Layer.makeMemoMapUnsafe()
  const child = Layer.forkMemoMapUnsafe(parent, { fresh: isFresh ? [layer] : [] })
  const scopes = [Scope.makeUnsafe(), Scope.makeUnsafe(), Scope.makeUnsafe()]
  run(Layer.buildWithMemoMap(layer, builtInParent ? parent : child, scopes[0]))
  run(Layer.buildWithMemoMap(layer, builtInParent ? child : parent, scopes[1]))
  run(Layer.buildWithMemoMap(layer, child, scopes[2]))
  const builds = builtInParent && !isFresh ? 1 : 2
  same(log.join(), Array(builds).fill("+a").join())
  for (const scope of scopes) run(Scope.close(scope, Exit.void))
  same(String(log.filter((event) => event === "-a").length), String(builds))
}

/** A layer that is built for a closed scope is released at once, and the memo map forgets it. */
export const closedScopeKeepsNothing = () => {
  if (!isFirst()) return
  const log: Array<string> = []
  const layer = make(log, A, "a")
  const memoMap = Layer.makeMemoMapUnsafe()
  const closed = Scope.makeUnsafe()
  run(Scope.close(closed, Exit.void))
  run(Layer.buildWithMemoMap(layer, memoMap, closed))
  same(log.join(), "+a,-a")
  const scope = Scope.makeUnsafe()
  run(Layer.buildWithMemoMap(layer, memoMap, scope))
  same(log.join(), "+a,-a,+a")
  run(Scope.close(scope, Exit.void))
  same(log.join(), "+a,-a,+a,-a")
}
