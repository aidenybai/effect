// @mutant internal/effect.ts :: return finalizer(scope.state.exit) => return finalizer(exitVoid)
// @mutant internal/effect.ts :: onExit(provideScope(self, scope), (exit) => onExit(provideScope(self, scope), (_, exit = exitVoid as any)
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Layer from "effect/Layer"
import * as ManagedRuntime from "effect/ManagedRuntime"
import * as Pool from "effect/Pool"
import * as Scope from "effect/Scope"
import { check, World } from "../../src/World.ts"
import { isFirst, run, same, show } from "./laws.ts"
import { make } from "./make.ts"

type Outcome = "succeeds" | "fails" | "dies"
const exitOf = (outcome: Outcome): Exit.Exit<number, string> =>
  outcome === "succeeds" ? Exit.succeed(1) : outcome === "fails" ? Exit.fail("1") : Exit.die(1)

/** `use` returns the result of its effect, and closes the scope with it. Finalizers run last to first, each with that result. */
export const closesWithTheResult = (outcome: Outcome, kind: "use" | "close", late: boolean) => {
  if (!isFirst()) return
  const world = new World()
  const scope = Scope.makeUnsafe()
  const log: Array<string> = []
  const add = (name: string) =>
    Scope.addFinalizerExit(scope, (exit) => Effect.sync(() => log.push(`${name} ${show(exit)}`)))
  const expected = show(exitOf(outcome))
  run(world, add("first"))
  run(world, add("second"))
  if (kind === "use") {
    const body = Effect.andThen(
      Effect.addFinalizer((exit) => Effect.sync(() => log.push(`body ${show(exit)}`))),
      exitOf(outcome)
    )
    same(show(run(world, Scope.use(body, scope))), expected)
  } else {
    run(world, Scope.close(scope, exitOf(outcome)))
  }
  if (late) run(world, add("late"))
  same(
    log.join(),
    [...(kind === "use" ? ["body"] : []), "second", "first", ...(late ? ["late"] : [])].map((name) =>
      `${name} ${expected}`
    ).join()
  )
}

/** `closeUnsafe` closes at once, and gives the finalizers that are left to run, or nothing. */
export const closesUnsafely = (count: 0 | 1 | 2 | 3, closedBefore: boolean) => {
  if (!isFirst()) return
  const world = new World()
  const scope = Scope.makeUnsafe()
  let finalized = 0
  for (let index = 0; index < count; index++) {
    run(world, Scope.addFinalizer(scope, Effect.sync(() => finalized++)))
  }
  if (closedBefore) run(world, Scope.close(scope, Exit.void))
  const before = finalized
  const rest = Scope.closeUnsafe(scope, Exit.void)
  same(scope.state._tag, "Closed")
  same(finalized, before)
  same(rest === undefined, closedBefore || count === 0)
  if (rest !== undefined) run(world, rest)
  same(finalized, count)
}

/** A finalizer that fails or dies doesn't stop the others, and the scope reports it. */
export const runsAllFinalizers = (first: Outcome, second: Outcome, strategy: "sequential" | "parallel") => {
  if (!isFirst()) return
  const world = new World()
  const scope = Scope.makeUnsafe(strategy)
  let finalized = 0
  const add = (outcome: Outcome) =>
    Scope.addFinalizer(
      scope,
      Effect.suspend(() => {
        finalized++
        return outcome === "succeeds" ? Effect.void : Effect.die(outcome)
      })
    )
  run(world, add(first))
  run(world, add(second))
  const exit = run(world, Scope.close(scope, Exit.void))
  same(finalized, 2)
  same(exit._tag === "Success", first === "succeeds" && second === "succeeds")
}

/** Each guard accepts its own type and nothing else. */
export const guards = (guard: "layer" | "runtime" | "pool", value: "layer" | "runtime" | "pool" | "scope") => {
  if (!isFirst()) return
  const world = new World()
  const values = {
    layer: Layer.empty,
    runtime: ManagedRuntime.make(Layer.empty),
    pool: make(world, Scope.provide(Pool.make({ acquire: Effect.succeed(1), size: 1 }), Scope.makeUnsafe())),
    scope: Scope.makeUnsafe()
  }
  const is = guard === "layer" ? Layer.isLayer : guard === "runtime" ? ManagedRuntime.isManagedRuntime : Pool.isPool
  check(is(values[value]) === (guard === value), `${guard} is wrong about ${value}`)
}
