// @heap 10000
// @mutant reactivity/Hydration.ts :: if (existing !== undefined) registry.ensureNode(existing.atom) => if (existing === undefined) continue
// @mutant internal/hydration.ts :: return incoming.timestamp >= current.timestamp => return true
// @mutant reactivity/Hydration.ts :: if (encodeInitialResultMode === "ignore" && isInitial) return => if (encodeInitialResultMode === "ignore") return
import * as Cause from "effect/Cause"
import * as Option from "effect/Option"
import * as AsyncResult from "effect/reactivity/AsyncResult"
import * as Atom from "effect/reactivity/Atom"
import * as AtomRegistry from "effect/reactivity/AtomRegistry"
import * as Hydration from "effect/reactivity/Hydration"
import * as Schema from "effect/Schema"
import { check } from "../../src/World.ts"

// The hash of a cause starts as a random number, and any number will do.
Math.random = () => 0.5
Date.now = () => 0

type Result = AsyncResult.AsyncResult<number, string>
type Index = 0 | 1 | 2 | 3 | 4 | 5

const results: ReadonlyArray<Result> = [
  AsyncResult.initial(),
  AsyncResult.success(1, { timestamp: 1 }),
  AsyncResult.success(2, { timestamp: 1 }),
  AsyncResult.success(3, { timestamp: 2, waiting: true }),
  AsyncResult.failure(Cause.fail("no")),
  AsyncResult.failure(Cause.fail("no"), { previousSuccess: Option.some(AsyncResult.success(4)), waiting: true })
]

const show = (result: Result): string =>
  result._tag === "Success"
    ? `success ${result.value} ${result.waiting} ${result.timestamp}`
    : `${result._tag} ${result.waiting} ${AsyncResult.getOrElse(result, () => "")}`

const user = Atom.make<Result>(AsyncResult.initial()).pipe(
  Atom.serializable({ key: "user", schema: AsyncResult.Schema({ success: Schema.Number, error: Schema.String }) })
)
const count = Atom.make(0).pipe(Atom.serializable({ key: "count", schema: Schema.Number }))
const local = Atom.make(0)

const makeRegistry = () => AtomRegistry.make({ scheduleTask: () => () => {} })

/** The state of a server, as JSON. */
const render = (result: Result, value: number) => {
  const server = makeRegistry()
  server.set(user, result)
  server.set(count, value)
  server.set(local, 5)
  const state = Hydration.dehydrate(server)
  check(
    state.length === (result._tag === "Initial" ? 1 : 2),
    "the state holds an atom that isn't serializable or has no result yet"
  )
  return JSON.parse(JSON.stringify(state)) as typeof state
}

export const aNewClientHasTheStateOfTheServer = (index: Index, value: 0 | 1) => {
  const client = makeRegistry()
  Hydration.hydrate(client, render(results[index], value))
  check(client.get(count) === value, "the client has another number")
  check(show(client.get(user)) === show(results[index]), "the client has another result")
  check(client.get(local) === 0, "a local atom left the server")
}

/** A client that has the atoms hears of the change at once, and keeps a newer result. */
export const aRunningClientTakesNewerState = (index: Index, current: Index, value: 0 | 1) => {
  const client = makeRegistry()
  const heard: Array<string> = []
  client.set(user, results[current])
  client.subscribe(user, (result) => {
    heard.push(show(result))
  })
  client.subscribe(count, (value) => {
    heard.push(String(value))
  })
  Hydration.hydrate(client, render(results[index], value))
  const incoming = results[index]
  const before = results[current]
  const isKept = incoming._tag === "Initial" ||
    (incoming._tag === "Success" && before._tag === "Success" && incoming.timestamp < before.timestamp)
  const expected = isKept ? before : incoming
  check(heard.includes(show(expected)) || show(expected) === show(before), "a subscriber didn't hear the result")
  check(heard.includes("1") === (value === 1), "a subscriber didn't hear the number")
  check(show(client.get(user)) === show(expected), "the client should keep the newer result")
  check(client.get(count) === value, "the client has another number")
}

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0
