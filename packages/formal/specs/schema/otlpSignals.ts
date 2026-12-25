/** Builds the OTLP signals from options or environment variables, and collects what they send. */
import * as ConfigProvider from "effect/ConfigProvider"
import * as Context from "effect/Context"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as HttpBody from "effect/http/HttpBody"
import * as HttpClient from "effect/http/HttpClient"
import type { HttpClientError } from "effect/http/HttpClientError"
import type { HttpClientRequest } from "effect/http/HttpClientRequest"
import * as Layer from "effect/Layer"
import * as Logger from "effect/Logger"
import * as Metric from "effect/Metric"
import * as OtlpExporter from "effect/observability/OtlpExporter"
import { OtlpSerialization } from "effect/observability/OtlpSerialization"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

export type Kind = "logs" | "metrics" | "traces"

export interface Sent {
  readonly url: string
  readonly headers: Record<string, string | undefined>
}

export interface Signals {
  readonly world: World
  /** Whether the layer was built. */
  readonly isBuilt: boolean
  /** Runs an effect with the services of the layer. */
  readonly run: <A, E>(effect: Effect.Effect<A, E, any>) => A
  /** Sends what is buffered, and gives the bodies in the order of the requests. */
  readonly flush: () => { readonly sent: ReadonlyArray<Sent>; readonly data: Record<Kind, ReadonlyArray<any>> }
}

const maxSteps = 50

export const build = (layer: Layer.Layer<any, any, any>, env: Record<string, string> = {}): Signals => {
  const world = new World()
  world.now = 5
  const sent: Array<Sent> = []
  const data: Record<Kind, Array<any>> = { logs: [], metrics: [], traces: [] }
  const record = (kind: Kind) => (body: unknown) => {
    data[kind].push(body)
    return HttpBody.empty
  }
  const client = HttpClient.makeWith<HttpClientError, never, HttpClientError, never>(
    (request) =>
      Effect.flatMap(request, ({ headers, url }: HttpClientRequest) => {
        sent.push({ url, headers: { ...headers } })
        return Effect.succeed({ status: 200, headers: {}, arrayBuffer: Effect.void } as any)
      }),
    Effect.succeed as any
  )
  const base = world.context.pipe(
    Context.add(Logger.CurrentLoggers, new Set()),
    Context.add(ConfigProvider.ConfigProvider, ConfigProvider.fromEnv({ env })),
    Context.add(Metric.MetricRegistry, new Map()),
    Context.add(HttpClient.HttpClient, client),
    Context.add(OtlpSerialization, {
      logs: record("logs"),
      metrics: record("metrics"),
      traces: record("traces")
    })
  ) as Context.Context<any>
  const settle = <A, E>(effect: Effect.Effect<A, E, any>, context: Context.Context<any>): Exit.Exit<A, E> => {
    const fiber = Effect.runForkWith(context)(effect, { scheduler: world.scheduler })
    for (let step = 0; step < maxSteps && fiber.pollUnsafe() === undefined; step++) world.runBatch()
    const exit = fiber.pollUnsafe()
    if (exit === undefined) throw new Error("the effect doesn't end")
    return exit
  }
  const built = settle(Layer.buildWithScope(layer, Scope.makeUnsafe()) as Effect.Effect<Context.Context<any>>, base)
  const context = Exit.isSuccess(built) ? Context.merge(base, built.value) : base
  const run = <A, E>(effect: Effect.Effect<A, E, any>): A => {
    const exit = settle(effect, context)
    if (Exit.isFailure(exit)) throw new Error("the effect fails", { cause: exit.cause })
    return exit.value
  }
  return {
    world,
    isBuilt: Exit.isSuccess(built),
    run,
    flush: () => {
      run(Effect.flatMap(Effect.service(OtlpExporter.Flusher), (flusher) => flusher.flush))
      return { sent, data }
    }
  }
}
