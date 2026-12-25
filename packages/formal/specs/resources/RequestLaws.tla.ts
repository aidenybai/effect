// @mutant RequestResolver.ts :: const entry = requests[i++] => const entry = requests[0]
// @mutant RequestResolver.ts :: const size = Count.normalizeNonEmpty(n) => const size = n
// @mutant RequestResolver.ts :: internal.equalBatchKeys.add(batchKey) => void 0
// @mutant RequestResolver.ts :: before(entries), => Effect.succeed(undefined as any),
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Equal from "effect/Equal"
import * as Exit from "effect/Exit"
import * as Hash from "effect/Hash"
import * as Request from "effect/Request"
import * as RequestResolver from "effect/RequestResolver"
import { check, World } from "../../src/World.ts"
import { isFirst, run, same, show } from "./laws.ts"

class Get extends Request.TaggedClass("Get")<{ readonly id: number }, number, string> {}
class Other extends Request.TaggedClass("Other")<{ readonly id: number }, number, string> {}
interface Plain extends Request.Request<number, string> {
  readonly _tag: "Plain"
  readonly id: number
}
const Plain = Request.tagged<Plain>("Plain")
const Untagged = Request.of<Request.Request<number, string> & { readonly id: number }>()

type Outcome = "succeeds" | "fails" | "dies"
const effectOf = (outcome: Outcome, value: number): Effect.Effect<number, string> =>
  outcome === "succeeds" ? Effect.succeed(value) : outcome === "fails" ? Effect.fail(`${value}`) : Effect.die(value)
const shown = (outcome: Outcome, value: number): string =>
  outcome === "succeeds" ? `${value}` : outcome === "fails" ? `Fail(${value})` : `Die(${value})`

/** Asks for all requests at once, and returns their answers in order. */
const ask = <A extends Request.Any>(
  resolver: RequestResolver.RequestResolver<A>,
  requests: ReadonlyArray<A>
): string => {
  const exit = run(
    new World(),
    Effect.forEach(
      requests,
      (request) => Effect.exit(Effect.request(request, resolver) as Effect.Effect<unknown, unknown>),
      { concurrency: "unbounded" }
    )
  )
  return exit._tag === "Success" ? exit.value.map(show).join(" ") : show(exit)
}

/** Requests are equal exactly when their fields are, whichever way they are made, and equal ones have the same hash. */
export const comparesFields = (a: 0 | 1, b: 0 | 1, kind: "class" | "tagged" | "of") => {
  if (!isFirst()) return
  const make = (id: number): Request.Any =>
    kind === "class" ? new Get({ id }) : kind === "tagged" ? Plain({ id }) : Untagged({ id })
  const [left, right] = [make(a), make(b)]
  check(Request.isRequest(left) && !Request.isRequest({ id: a }), "isRequest is wrong")
  check(Equal.equals(left, right) === (a === b), "equality isn't that of the fields")
  check(a !== b || Hash.hash(left) === Hash.hash(right), "equal requests have different hashes")
  check(!Equal.equals(new Get({ id: a }), new Other({ id: a })), "requests with different tags are equal")
}

/** `succeed`, `fail`, `failCause`, `complete` and `completeEffect` answer with what they are given, and only once. */
export const completesOnce = (
  first: "succeed" | "fail" | "failCause" | "complete" | "completeEffect",
  outcome: Outcome
) => {
  if (!isFirst()) return
  const resolver = RequestResolver.make<Get>(([entry]) =>
    Effect.andThen(
      first === "succeed"
        ? Request.succeed(entry, 1)
        : first === "fail"
        ? Request.fail(entry, "1")
        : first === "failCause"
        ? Request.failCause(entry, Cause.die(1))
        : first === "complete"
        ? Request.complete(entry, Exit.succeed(1))
        : Request.completeEffect(entry, effectOf(outcome, 1)),
      Request.succeed(entry, 2)
    )
  )
  const expected = first === "fail"
    ? "Fail(1)"
    : first === "failCause"
    ? "Die(1)"
    : first === "completeEffect"
    ? shown(outcome, 1)
    : "1"
  same(ask(resolver, [new Get({ id: 0 })]), expected)
}

/** Each request gets the answer that belongs to it, from every constructor of resolvers. */
export const answersInOrder = (kind: "function" | "batched" | "effect" | "tagged", first: Outcome, second: Outcome) => {
  if (!isFirst()) return
  const outcomes = [first, second]
  const requests = [new Get({ id: 0 }), new Get({ id: 1 })]
  if (kind === "effect") {
    const resolver = RequestResolver.fromEffect<Get>(({ request }) => effectOf(outcomes[request.id], request.id))
    return same(ask(resolver, requests), `${shown(first, 0)} ${shown(second, 1)}`)
  }
  if (kind === "tagged") {
    // The answers of one tag don't depend on those of another.
    const resolver = RequestResolver.fromEffectTagged<Get | Other>()({
      Get: (entries) => Effect.as(effectOf(first, 7), entries.map((entry) => entry.request.id)),
      Other: (entries) => Effect.as(effectOf(second, 8), entries.map((entry) => 10 + entry.request.id))
    })
    const [a, b] = first === "succeeds" ? ["0", "1"] : [shown(first, 7), shown(first, 7)]
    const c = second === "succeeds" ? "12" : shown(second, 8)
    return same(ask<Get | Other>(resolver, [requests[0], new Other({ id: 2 }), requests[1]]), `${a} ${c} ${b}`)
  }
  same(
    ask(
      kind === "function"
        ? RequestResolver.fromFunction<Get>((entry) => entry.request.id * 10)
        : RequestResolver.fromFunctionBatched<Get>((entries) => entries.map((entry) => entry.request.id * 10)),
      requests
    ),
    "0 10"
  )
}

/** A resolver that fails or dies gives its cause to the requests that it didn't complete. */
export const sharesFailures = (outcome: Outcome, completesFirst: boolean) => {
  if (!isFirst()) return
  const resolver = RequestResolver.make<Get>((entries) => {
    if (completesFirst) entries[0].completeUnsafe(Exit.succeed(5))
    return Effect.asVoid(effectOf(outcome, 9))
  })
  const missing = outcome === "succeeds"
    ? "Die(Error: Effect.request: RequestResolver did not complete request)"
    : shown(outcome, 9)
  same(ask(resolver, [new Get({ id: 0 }), new Get({ id: 1 })]), `${completesFirst ? "5" : missing} ${missing}`)
}

/** `batchN` never sends more than `n` requests at once, and at least one. The rest go in later batches, in order. */
export const limitsBatches = (n: -1 | 0 | 1 | 2 | 3 | 4 | 5, count: 1 | 2 | 3 | 4, half: boolean) => {
  if (!isFirst()) return
  const sizes: Array<number> = []
  const resolver = RequestResolver.batchN(
    RequestResolver.fromFunctionBatched<Get>((entries) => {
      sizes.push(entries.length)
      return entries.map((entry) => entry.request.id)
    }),
    half ? n + 0.5 : n
  )
  const ids = Array.from({ length: count }, (_, id) => id)
  same(ask(resolver, ids.map((id) => new Get({ id }))), ids.join(" "))
  const size = Math.max(1, n)
  same(
    sizes.join(),
    Array.from({ length: Math.ceil(count / size) }, (_, index) => Math.min(size, count - index * size)).join()
  )
}

/** A batch has the requests of one key, and a request goes to the batch of its own key. */
export const groupsByKey = (a: 0 | 1 | 2, b: 0 | 1 | 2, c: 0 | 1 | 2, kind: "make" | "grouped") => {
  if (!isFirst()) return
  const batches: Array<string> = []
  const keys = [a, b, c]
  // Equal keys are one key, also when they are different objects.
  const key = ({ request }: Request.Entry<Get>) => new Get({ id: keys[request.id] })
  const runAll = (entries: ReadonlyArray<Request.Entry<Get>>, group: unknown) =>
    Effect.sync(() => {
      batches.push(`${(group as Get).id}:${entries.map((entry) => entry.request.id).join("")}`)
      for (const entry of entries) entry.completeUnsafe(Exit.succeed(entry.request.id))
    })
  const resolver = kind === "make"
    ? RequestResolver.makeGrouped<Get, Get>({ key, resolver: runAll })
    : RequestResolver.grouped(RequestResolver.make<Get>(runAll), key)
  same(ask(resolver, [0, 1, 2].map((id) => new Get({ id }))), "0 1 2")
  same(
    batches.join(),
    Array.from(new Set(keys), (group) => `${group}:${[0, 1, 2].filter((id) => keys[id] === group).join("")}`).join()
  )
}

/** `around` runs `before`, the resolver and `after` in this order, and `after` also when the resolver fails. */
export const runsAround = (before: Outcome, body: Outcome) => {
  if (!isFirst()) return
  const log: Array<string> = []
  const resolver = RequestResolver.around(
    RequestResolver.make<Get>(([entry]) => {
      log.push("body")
      return Effect.flatMap(effectOf(body, 1), (value) => Request.succeed(entry, value))
    }),
    () => {
      log.push("before")
      return effectOf(before, 3)
    },
    (_, value) => Effect.sync(() => log.push(`after ${value}`))
  )
  same(ask(resolver, [new Get({ id: 0 })]), before === "succeeds" ? shown(body, 1) : shown(before, 3))
  same(log.join(), before === "succeeds" ? "before,body,after 3" : "before")
}

/** The faster resolver of a race answers, on either side, and `never` never does. */
export const races = (neverIsFirst: boolean, outcome: "succeeds" | "slow") => {
  if (!isFirst()) return
  const answers = (value: number) =>
    RequestResolver.make<Get>(([entry]) => Effect.andThen(Effect.yieldNow, Request.succeed(entry, value)))
  const slow: RequestResolver.RequestResolver<Get> = outcome === "slow"
    ? RequestResolver.make<Get>(([entry]) => Effect.andThen(Effect.never, Request.succeed(entry, 2)))
    : RequestResolver.never as RequestResolver.RequestResolver<any>
  same(
    ask(neverIsFirst ? RequestResolver.race(slow, answers(1)) : RequestResolver.race(answers(1), slow), [
      new Get({ id: 0 })
    ]),
    "1"
  )
}
