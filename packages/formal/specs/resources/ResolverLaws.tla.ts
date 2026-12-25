// @mutant RequestResolver.ts :: if (strategy === "lru") { => if (strategy === "fifo") {
// @mutant RequestResolver.ts :: batchSize: entries.length, => batchSize: 1,
// @mutant RequestResolver.ts :: seen.has(span.value) => false
// @mutant RequestResolver.ts :: delay: Effect.sleep(duration) => delay: Effect.yieldNow
import * as Cache from "effect/Cache"
import * as Effect from "effect/Effect"
import * as Request from "effect/Request"
import * as RequestResolver from "effect/RequestResolver"
import { check, World } from "../../src/World.ts"
import { isFirst, run, same, show } from "./laws.ts"
import { make } from "./make.ts"

class Get extends Request.Class<{ readonly id: number }, number, string> {}

/** A resolver that writes the requests of each batch to `batches`. */
const log = (batches: Array<string>) =>
  RequestResolver.fromFunctionBatched<Get>((entries) => {
    batches.push(entries.map((entry) => entry.request.id).join(""))
    return entries.map((entry) => entry.request.id)
  })

/** A full `withCache` forgets the request that was used least recently, or with "fifo" the one that came first. */
export const evicts = (first: 0 | 1, second: 0 | 1, strategy: "lru" | "fifo") => {
  if (!isFirst()) return
  const world = new World()
  const batches: Array<string> = []
  const resolver = make(world, RequestResolver.withCache(log(batches), { capacity: 2, strategy }))
  const asked: Array<number> = [0, 1, first, second, 2, 0, 1]
  let kept: Array<number> = []
  let expected = ""
  for (const id of asked) {
    same(show(run(world, Effect.request(new Get({ id }), resolver))), id)
    if (kept.includes(id)) {
      if (strategy === "lru") kept = [...kept.filter((other) => other !== id), id]
      continue
    }
    expected += id
    kept = [...kept, id].slice(-2)
  }
  same(batches.join(""), expected)
}

/** `asCache` runs an equal request again only when its time to live is over. */
export const cachesFor = (wait: 0 | 5 | 10, sameId: boolean) => {
  if (!isFirst()) return
  const world = new World()
  const batches: Array<string> = []
  const cache = make(world, RequestResolver.asCache(log(batches), { capacity: 2, timeToLive: () => 10 }))
  same(show(run(world, Cache.get(cache, new Get({ id: 0 })))), 0)
  world.now += wait
  const id = sameId ? 0 : 1
  same(show(run(world, Cache.get(cache, new Get({ id })))), id)
  same(batches.join(""), sameId && wait < 10 ? "0" : `0${id}`)
}

/** `setDelay` collects for this long, and `setDelayEffect` until its effect ends. */
export const collectsFor = (kind: "duration" | "effect", second: 0 | 5 | 10 | 15) => {
  if (!isFirst()) return
  const world = new World()
  const batches: Array<string> = []
  const resolver = kind === "duration"
    ? RequestResolver.setDelay(log(batches), 10)
    : RequestResolver.setDelayEffect(log(batches), Effect.sleep(10))
  world.fork(Effect.request(new Get({ id: 0 }), resolver))
  world.fork(Effect.delay(Effect.request(new Get({ id: 1 }), resolver), second))
  const settle = () => {
    while (world.runBatch()) { /* until nothing is left */ }
  }
  settle()
  same(batches.join(), "")
  while (world.runTimer()) settle()
  check(
    second === 10 ? ["01", "0,1"].includes(batches.join()) : batches.join() === (second < 10 ? "01" : "0,1"),
    `${batches}`
  )
}

/** `withSpan` runs the batch in a span that says its size, and links it once to each span that asked. */
export const spansBatches = (sharesSpan: boolean) => {
  if (!isFirst()) return
  const world = new World()
  let seen = ""
  const resolver = RequestResolver.withSpan(
    RequestResolver.make<Get>((entries) =>
      Effect.flatMap(Effect.orDie(Effect.currentSpan), (span) => {
        seen = `${span.name} ${span.attributes.get("batchSize")} ${span.links.length}`
        return Effect.forEach(entries, (entry) => Request.succeed(entry, 1), { discard: true })
      })
    ),
    "batch"
  )
  const ask = (id: number) => Effect.request(new Get({ id }), resolver)
  const both = Effect.all([
    sharesSpan ? ask(0) : Effect.withSpan(ask(0), "first"),
    sharesSpan ? ask(1) : Effect.withSpan(ask(1), "second")
  ], { concurrency: "unbounded" })
  same(show(run(world, Effect.withSpan(both, "outer"))), "1,1")
  same(seen, `batch 2 ${sharesSpan ? 1 : 2}`)
}
