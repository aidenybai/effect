// @mutant Layer.ts :: effect(service, internalEffect.map(service, f)) => effect(service, service as any)
// @mutant Layer.ts :: internalEffect.orDie(self.build(memoMap, scope)) => self.build(memoMap, scope) as any
import * as Cause from "effect/Cause"
import * as Context from "effect/Context"
import * as Data from "effect/Data"
import * as Effect from "effect/Effect"
import * as Layer from "effect/Layer"
import * as Scope from "effect/Scope"
import * as Tracer from "effect/Tracer"
import { check, World } from "../../src/World.ts"
import { isFirst, run, same, show } from "./laws.ts"

const A = Context.Service<string>("A")
const B = Context.Service<string>("B")
type Outcome = "succeeds" | "fails" | "dies"

const effectOf = (outcome: Outcome, value: string): Effect.Effect<string, string> =>
  outcome === "succeeds" ? Effect.succeed(value) : outcome === "fails" ? Effect.fail(value) : Effect.die(value)
const shown = (outcome: Outcome, value: string): string =>
  outcome === "succeeds" ? value : outcome === "fails" ? `Fail(${value})` : `Die(${value})`

/** Builds a layer, and shows the services A and B or the failure. */
const build = (layer: Layer.Layer<never, any>): string =>
  show(run(
    new World(),
    Effect.scoped(Effect.map(Layer.build(layer), (context) =>
      [A, B].map((key) =>
        Context.getOrUndefined(context, key) ?? "-"
      ).join("")))
  ))

/** Each constructor gives its services, does its work when it is built and not before, and only once for one memo map. */
export const constructs = (
  kind:
    | "succeed"
    | "succeedContext"
    | "sync"
    | "syncContext"
    | "effect"
    | "effectContext"
    | "effectDiscard"
    | "suspend"
    | "unwrap"
    | "fromBuildMemo"
    | "empty",
  twice: boolean
) => {
  if (!isFirst()) return
  let runs = 0
  const get = () => {
    runs++
    return "a"
  }
  const context = () => Context.make(A, get()).pipe(Context.add(B, "b"))
  const layers: Record<typeof kind, () => Layer.Layer<never>> = {
    succeed: () => Layer.succeed(A, "a"),
    succeedContext: () => Layer.succeedContext(Context.make(A, "a").pipe(Context.add(B, "b"))),
    sync: () => Layer.sync(A, get),
    syncContext: () => Layer.syncContext(context),
    effect: () => Layer.effect(A, Effect.sync(get)),
    effectContext: () => Layer.effectContext(Effect.sync(context)),
    effectDiscard: () => Layer.effectDiscard(Effect.sync(get)),
    suspend: () => Layer.suspend(() => Layer.succeed(A, get())),
    unwrap: () => Layer.unwrap(Effect.sync(() => Layer.succeed(A, get()))),
    fromBuildMemo: () => Layer.fromBuildMemo(() => Effect.sync(() => Context.make(A, get()))),
    empty: () => Layer.empty
  }
  const layer = layers[kind]()
  same(runs, 0)
  same(
    build(twice ? Layer.merge(layer, layer) : layer),
    kind.endsWith("Context") ? "ab" : kind === "effectDiscard" || kind === "empty" ? "--" : "a-"
  )
  same(runs, kind === "succeed" || kind === "succeedContext" || kind === "empty" ? 0 : 1)
}

/** `flatMap`, `tap`, `tapError` and `tapCause` see the result of the layer. What they return, or how they fail, counts as documented. */
export const continues = (
  kind: "flatMap" | "tap" | "tapError" | "tapCause",
  outcome: Outcome,
  next: Outcome
) => {
  if (!isFirst()) return
  let seen = "nothing"
  const layer = Layer.effect(A, effectOf(outcome, "a"))
  const see = (value: string) =>
    Effect.suspend(() => {
      seen = value
      return effectOf(next, "n")
    })
  const actual = build(
    kind === "flatMap"
      ? Layer.flatMap(layer, (context) => Layer.effect(B, see(Context.get(context, A))))
      : kind === "tap"
      ? Layer.tap(layer, (context) => see(Context.get(context, A)))
      : kind === "tapError"
      ? Layer.tapError(layer, see)
      : Layer.tapCause(layer, (cause) => see(Cause.squash(cause) as string))
  )
  const isSeen = kind === "tapError" ? outcome === "fails" : kind === "tapCause"
    ? outcome !== "succeeds"
    : outcome === "succeeds"
  same(seen, isSeen ? "a" : "nothing")
  if (isSeen && next !== "succeeds") return check(actual.includes(shown(next, "n")), `${actual} hides the failure`)
  same(actual, outcome !== "succeeds" ? shown(outcome, "a") : kind === "flatMap" ? "-n" : "a-")
}

class Known extends Data.TaggedError("Known")<{ readonly value: string }> {}
class Unknown extends Data.TaggedError("Unknown")<{ readonly value: string }> {}

/** `catchCause` recovers from everything, `catchTag` from its tag only, and `orDie` turns failures into defects. */
export const recovers = (
  kind: "catchCause" | "catchTag" | "orDie",
  outcome: "succeeds" | "known" | "unknown" | "dies"
) => {
  if (!isFirst()) return
  const [known, unknown] = [new Known({ value: "k" }), new Unknown({ value: "u" })]
  const layer: Layer.Layer<string, Known | Unknown> = Layer.effect(
    A,
    outcome === "succeeds"
      ? Effect.succeed("a")
      : outcome === "known" || outcome === "unknown"
      ? Effect.fail<Known | Unknown>(outcome === "known" ? known : unknown)
      : Effect.die("d")
  )
  const fallback = () => Layer.succeed(B, "f")
  const exit = run(
    new World(),
    Effect.scoped(Effect.map(
      Layer.build(
        kind === "catchCause"
          ? Layer.catchCause(layer, fallback)
          : kind === "catchTag"
          ? Layer.catchTag(layer, "Known", fallback)
          : Layer.orDie(layer)
      ),
      (context) => `${Context.getOrUndefined(context, A)} ${Context.getOrUndefined(context, B)}`
    ))
  )
  if (outcome === "succeeds") return same(show(exit), "a undefined")
  if (kind === "catchCause" || kind === "catchTag" && outcome === "known") return same(show(exit), "undefined f")
  check(exit._tag === "Failure" && exit.cause.reasons.length === 1, "one reason is expected")
  const reason = (exit as any).cause.reasons[0]
  const failure = outcome === "known" ? known : outcome === "unknown" ? unknown : "d"
  same(reason._tag, kind === "orDie" || outcome === "dies" ? "Die" : "Fail")
  check((reason._tag === "Die" ? reason.defect : reason.error) === failure, "the failure changed")
}

/** `updateService` changes what a layer sees of a service, and nobody else. */
export const updatesServices = (merged: boolean) => {
  if (!isFirst()) return
  const uses = Layer.effect(B, Effect.service(A))
  const updated = Layer.updateService(uses, A, (value) => `${value}!`)
  same(
    build(merged ? Layer.provideMerge(updated, Layer.succeed(A, "a")) : Layer.provide(updated, Layer.succeed(A, "a"))),
    merged ? "aa!" : "-a!"
  )
}

/** `launch` keeps its layer until it is interrupted, and then releases it. */
export const launches = (outcome: Outcome) => {
  if (!isFirst()) return
  const world = new World()
  const log: Array<string> = []
  const fiber = world.fork(Layer.launch(Layer.effect(
    A,
    Effect.andThen(
      Effect.acquireRelease(Effect.sync(() => log.push("open")), () => Effect.sync(() => log.push("release"))),
      effectOf(outcome, "a")
    )
  )))
  world.runBatch()
  same(log.join(), outcome === "succeeds" ? "open" : "open,release")
  if (outcome !== "succeeds") return same(show(fiber.pollUnsafe()!), shown(outcome, "a"))
  check(fiber.pollUnsafe() === undefined, "launch has to wait")
  fiber.interruptUnsafe()
  world.runBatch()
  same(log.join(), "open,release")
  same(show(fiber.pollUnsafe()!), "Interrupt")
}

interface Mocked {
  readonly given: Effect.Effect<number>
  readonly missing: Effect.Effect<number>
  readonly missingFunction: (value: number) => Effect.Effect<number>
}
const Mocked = Context.Service<Mocked>("Mocked")

/** The members that `mock` isn't given die when they are used, and the others work. */
export const mocks = (member: "given" | "missing" | "missingFunction") => {
  if (!isFirst()) return
  const use = Effect.flatMap(
    Effect.service(Mocked),
    (service) => member === "missingFunction" ? service.missingFunction(1) : service[member]
  )
  const exit = run(new World(), Effect.provide(use, Layer.mock(Mocked, { given: Effect.succeed(1) })))
  if (member === "given") return same(show(exit), "1")
  check(exit._tag === "Failure" && exit.cause.reasons[0]._tag === "Die", "a missing member has to die")
}

/** The span of a layer is the parent while it is built, and ends when its scope closes. A span that is given stays open. */
export const spansLayers = (kind: "span" | "withSpan" | "parentSpan" | "withParentSpan") => {
  if (!isFirst()) return
  const world = new World()
  let parent: Tracer.AnySpan | undefined
  let isOpen = false
  const outer = run(world, Effect.makeSpan("outer"))
  if (outer._tag === "Failure") throw new Error("a span can always be made")
  const isOver = (span: Tracer.AnySpan) => span._tag === "Span" && span.status._tag === "Ended"
  const layer = Layer.effect(
    A,
    Effect.map(Effect.serviceOption(Tracer.ParentSpan), (option) => {
      parent = option._tag === "Some" ? option.value : undefined
      isOpen = parent !== undefined && !isOver(parent)
      return "a"
    })
  )
  const traced = kind === "span"
    ? Layer.provide(layer, Layer.span("inner"))
    : kind === "withSpan"
    ? Layer.withSpan(layer, "inner")
    : kind === "parentSpan"
    ? Layer.provide(layer, Layer.parentSpan(outer.value))
    : Layer.withParentSpan(layer, outer.value)
  same(build(traced), "a-")
  check(isOpen, "the layer has no open span")
  const isGiven = kind === "parentSpan" || kind === "withParentSpan"
  same(parent === outer.value, isGiven)
  same(isOver(parent!), !isGiven)
}

/** The scope that `fromBuild` gives is closed when the build fails, and with the scope of the layer when it doesn't. */
export const closesItsScope = (outcome: Outcome) => {
  if (!isFirst()) return
  const world = new World()
  const log: Array<string> = []
  const layer = Layer.fromBuild((_, scope) =>
    Effect.andThen(
      Scope.addFinalizer(scope, Effect.sync(() => log.push("closed"))),
      Effect.map(effectOf(outcome, "a"), (value) => Context.make(A, value))
    )
  )
  run(
    world,
    Effect.scoped(Effect.onExit(Layer.build(layer), () => Effect.sync(() => log.push("built"))))
  )
  same(log.join(), outcome === "succeeds" ? "built,closed" : "closed,built")
}
