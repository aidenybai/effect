// @mutant RcMap.ts :: return MutableHashMap.has(self.state.map, key) => return true
// @mutant LayerMap.ts :: if (!Duration.isZero(rcMap.idleTimeToLive(key))) { => if (true) {
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Layer from "effect/Layer"
import * as LayerMap from "effect/LayerMap"
import * as LayerRef from "effect/LayerRef"
import * as Option from "effect/Option"
import * as RcMap from "effect/RcMap"
import * as Scope from "effect/Scope"
import { check, World } from "../../src/World.ts"
import { isFirst, run, same, show } from "./laws.ts"
import { make } from "./make.ts"

type Key = "a" | "b"
const Value = Context.Service<string>("Value")

/** What `RcMap` says about its keys without a lookup, for every pair of a used and an asked key. */
export const readsWithoutLookup = (used: Key, asked: Key, idle: 0 | 10, outcome: "succeeds" | "fails") => {
  if (!isFirst()) return
  const world = new World()
  const owner = Scope.makeUnsafe()
  let lookups = 0
  const map = make(
    world,
    Scope.provide(
      RcMap.make({
        lookup: (key: Key) =>
          Effect.suspend(() => {
            lookups++
            return outcome === "succeeds" ? Effect.succeed(key) : Effect.fail(key)
          }),
        idleTimeToLive: idle
      }),
      owner
    )
  )
  const keys = Effect.map(RcMap.keys(map), (keys) => Array.from(keys).join())
  const option = Effect.scoped(Effect.map(RcMap.getOption(map, asked), Option.getOrElse(() => "none")))
  const observe = (isStored: boolean) => {
    same(show(run(world, RcMap.has(map, asked))), isStored && used === asked)
    same(show(run(world, keys)), isStored ? used : "")
    same(
      show(run(world, option)),
      !isStored || used !== asked ? "none" : outcome === "succeeds" ? used : `Fail(${used})`
    )
    same(lookups, before)
  }
  let before = 0
  observe(false)
  const user = Scope.makeUnsafe()
  same(show(run(world, Scope.provide(RcMap.get(map, used), user))), outcome === "succeeds" ? used : `Fail(${used})`)
  before = 1
  observe(true)
  run(world, Scope.close(user, Exit.void))
  observe(idle > 0)
  if (idle > 0) {
    // `getOption` counts as a use, so the idle time starts again after it.
    world.runBatch()
    while (world.runTimer()) while (world.runBatch()) { /* until nothing is left */ }
    observe(false)
  }
  run(world, Scope.close(owner, Exit.void))
  same(show(run(world, RcMap.has(map, asked))), false)
  same(show(run(world, option)), "none")
  same(show(run(world, keys)), "Interrupt")
}

class Values extends LayerMap.Service<Values>()("Values", {
  lookup: (key: Key) => Layer.succeed(Value, `${key}!`)
}) {}

/** `LayerMap.fromRecord` and `LayerMap.Service` give the layer of each key. */
export const givesLayers = (key: Key, kind: "record" | "service", reads: "get" | "context") => {
  if (!isFirst()) return
  const world = new World()
  const value = Effect.service(Value)
  const effect = kind === "record"
    ? Effect.flatMap(
      LayerMap.fromRecord({ a: Layer.succeed(Value, "a!"), b: Layer.succeed(Value, "b!") }),
      (map) =>
        reads === "get"
          ? Effect.provide(value, map.get(key))
          : Effect.map(map.contextEffect(key), (context) => Context.get(context, Value))
    )
    : (reads === "get"
      ? Effect.provide(value, Values.get(key))
      : Effect.map(Values.contextEffect(key), (context) => Context.get(context, Value))).pipe(
        Effect.provide(Values.layer)
      )
  same(show(run(world, Effect.scoped(effect))), `${key}!`)
}

/** Preloading builds the layers of all keys whose idle time isn't zero, and a later use shares them. */
export const preloads = (idle: 0 | 10, key: Key) => {
  if (!isFirst()) return
  const world = new World()
  const builds: Array<Key> = []
  const layer = (key: Key) =>
    Layer.effect(
      Value,
      Effect.sync(() => {
        builds.push(key)
        return key
      })
    )
  const owner = Scope.makeUnsafe()
  const map = make(
    world,
    Scope.provide(
      LayerMap.fromRecord({ a: layer("a"), b: layer("b") }, { preload: true, idleTimeToLive: idle }),
      owner
    )
  )
  same(builds.join(), idle === 0 ? "" : "a,b")
  const option = Effect.scoped(Effect.map(map.contextEffectOption(key), Option.isSome))
  same(show(run(world, option)), idle > 0)
  same(
    show(run(world, Effect.scoped(Effect.map(map.contextEffect(key), (context) => Context.get(context, Value))))),
    key
  )
  same(builds.join(), idle === 0 ? key : "a,b")
  run(world, Scope.close(owner, Exit.void))
}

class Shared extends LayerRef.Service<Shared>()("Shared", {
  layer: Layer.effect(Value, Effect.sync(() => `${++builds}`)),
  idleTimeToLive: 10
}) {}
let builds = 0

/** `LayerRef.Service` shares one build until it is invalidated. */
export const sharesOneBuild = (invalidates: boolean) => {
  if (!isFirst()) return
  const world = new World()
  const read = Effect.provide(Effect.service(Value), Shared.get)
  const exit = run(
    world,
    Effect.gen(function*() {
      const first = yield* read
      if (invalidates) yield* Shared.invalidate
      return `${first} ${yield* read}`
    }).pipe(Effect.provide(Shared.layer))
  )
  check(show(exit) === (invalidates ? "1 2" : "1 1"), show(exit))
}
