// @heap 10000
// @mutant reactivity/Hydration.ts :: if (shouldHydrate(Option.getOrUndefined(node.valueOption()), decoded)) { => if (true) {
// @mutant reactivity/Hydration.ts :: registry.setSerializable(datom.key, resolvedValue) => registry.has(datom.key)
import * as AsyncResult from "effect/reactivity/AsyncResult"
import * as Atom from "effect/reactivity/Atom"
import * as AtomRegistry from "effect/reactivity/AtomRegistry"
import * as Hydration from "effect/reactivity/Hydration"
import * as Schema from "effect/Schema"

// The hash of a cause starts as a random number, and any number will do.
Math.random = () => 0.5
Date.now = () => 0

type Result = AsyncResult.AsyncResult<number, never>

/** A server that sends its state before the user is there, and the user when it has it. */
const user = Atom.make<Result>(AsyncResult.initial()).pipe(
  Atom.serializable({ key: "user", schema: AsyncResult.Schema({ success: Schema.Number }) })
)

const makeRegistry = () => AtomRegistry.make({ scheduleTask: () => () => {} })
const server = makeRegistry()
const client = makeRegistry()
server.mount(user)

let isSent = false
let isResolved = false
let isMounted = false
let heard: number | undefined = undefined
/** The time of the result that the client should show, which is its value too. */
let expected: number | undefined = undefined

const getTime = (result: Result) => result._tag === "Success" ? result.timestamp : undefined

export const send = () => {
  if (isSent) return false
  isSent = true
  Hydration.hydrate(client, Hydration.dehydrate(server, { encodeInitialAs: "promise" }))
}

/** @fair */
export const resolve = () => {
  if (!isSent || isResolved) return false
  isResolved = true
  server.set(user, AsyncResult.success(2, { timestamp: 2 }))
  if (expected === undefined || expected <= 2) expected = 2
}

/** The client gets the user on its own, before or after the server did. */
export const load = (time: 1 | 3) => {
  if (expected !== undefined && expected >= time) return false
  client.set(user, AsyncResult.success(time, { timestamp: time }))
  expected = time
}

export const mount = () => {
  if (isMounted) return false
  isMounted = true
  client.subscribe(user, (result) => {
    heard = getTime(result)
  }, { immediate: true })
}

export const showsTheNewest = () => !isMounted || heard === expected

export const hasTheNewest = () => {
  const node = client.getNodes().get("user") as any
  return node === undefined || node._value === undefined || getTime(node._value) === expected
}

/** @eventuallyAlways */
export const theUserArrives = () => isResolved || !isSent

/** @view */
export const view = () => [isSent, isResolved, isMounted, heard, expected, client.has(user)]
