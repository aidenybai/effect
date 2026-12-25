// @heap 10000
// @timeout 600
// @mutant graphql/GraphQLResolver.ts :: if (list.items.length !== keys.length) { => if (list.items.length < 0) {
// @mutant graphql/GraphQLResolver.ts :: for (const entry of slice.entries) entry.completeUnsafe(exit) => slice.entries[0].completeUnsafe(exit)
// @mutant internal/graphql.ts :: if (Object.hasOwn(data, prefix + key)) sliceData[key] = data[prefix + key] => if (Object.hasOwn(data, prefix + key)) sliceData[key] = data[prefixes[0] + key]
// @mutant graphql/GraphQLClient.ts :: if (endCursor === null) return paginationError( => if (endCursor === undefined) return paginationError(
// @mutant internal/graphql.ts :: !isStatusOk(result) || isReadonlyArrayNonEmpty(result.errors ?? []) || result.data === null || => isReadonlyArrayNonEmpty(result.errors ?? []) || result.data === null ||
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as GraphQL from "effect/graphql/GraphQL"
import * as GraphQLClient from "effect/graphql/GraphQLClient"
import type { GraphQLClientError } from "effect/graphql/GraphQLClientError"
import * as GraphQLGroup from "effect/graphql/GraphQLGroup"
import * as GraphQLProtocol from "effect/graphql/GraphQLProtocol"
import * as GraphQLResolver from "effect/graphql/GraphQLResolver"
import * as References from "effect/References"
import * as Schema from "effect/Schema"
import * as Stream from "effect/Stream"
import { check, World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

type Key = "a" | "b" | "c"

const Item = Schema.Union([
  Schema.Struct({ __typename: Schema.Literal("User"), id: Schema.String }),
  Schema.Struct({ __typename: Schema.Literal("Bot"), id: Schema.String })
])

const Nodes = GraphQL.query("Nodes", {
  document: "query Nodes($ids:[ID!]!){list{nodes(ids:$ids){__typename id}}}",
  variables: { ids: Schema.Array(Schema.String) },
  result: Schema.Struct({
    list: Schema.NullOr(Schema.Struct({
      pageInfo: Schema.optionalKey(Schema.Struct({ hasNextPage: Schema.Boolean })),
      nodes: Schema.NullOr(Schema.Array(Schema.NullOr(Item)))
    }))
  })
})

const User = GraphQL.query("User", {
  document: {
    variables: [{ name: "id", body: "ID!" }],
    selections: [{ name: "user", body: ["(id:$", "id", "){id}"] }],
    fragments: []
  },
  variables: { id: Schema.String },
  result: Schema.Struct({ user: Schema.Struct({ id: Schema.String }) })
})

const Pages = GraphQL.query("Pages", {
  document: "query Pages($after:String){all(after:$after){pageInfo{hasNextPage endCursor}}}",
  variables: { after: Schema.optional(Schema.NullOr(Schema.String)) },
  result: Schema.Struct({
    all: Schema.NullOr(Schema.Struct({
      pageInfo: Schema.Struct({ hasNextPage: Schema.Boolean, endCursor: Schema.NullOr(Schema.String) })
    }))
  })
})

const group = GraphQLGroup.make(Nodes, User, Pages)

/** Runs a call against a server, and returns the exit and the requests. */
const run = <A, E>(
  answer: (request: GraphQLProtocol.GraphQLRequest) => { readonly body: unknown; readonly status?: number },
  use: (client: GraphQLClient.GraphQLClient<GraphQLGroup.Operations<typeof group>>) => Effect.Effect<A, E>
) => {
  const world = new World()
  const requests: Array<GraphQLProtocol.GraphQLRequest> = []
  const fiber: Fiber.Fiber<A, E> = world.fork(
    GraphQLClient.make(group).pipe(
      Effect.flatMap(use),
      Effect.provideService(GraphQLProtocol.GraphQLProtocol, {
        execute: (request) =>
          Effect.sync(() => {
            requests.push(request)
            return answer(request)
          }),
        subscribe: () => Stream.die("unused")
      }),
      Effect.provideService(References.TracerEnabled, false)
    )
  )
  for (let steps = 0; fiber.pollUnsafe() === undefined && steps < 100; steps++) {
    if (!world.runBatch()) world.runTimer()
  }
  const exit = fiber.pollUnsafe()
  check(exit !== undefined, "never ends")
  return { exit: exit!, requests }
}

/** An item, or the name of the error. */
const nameOf = (exit: Exit.Exit<{ readonly id: string }, unknown>) => {
  if (Exit.isSuccess(exit)) return exit.value.id
  const error = Cause.squash(exit.cause)
  return Cause.isNoSuchElementError(error) ? "missing" : (error as GraphQLClientError).reason._tag
}

const resolveAll = <R>(keys: ReadonlyArray<Key>, get: (key: Key) => Effect.Effect<{ readonly id: string }, R>) =>
  Effect.forEach(keys, (key) => Effect.map(Effect.exit(get(key)), nameOf), { concurrency: "unbounded" })

type Problem = "nothing" | "short" | "more" | "null list" | "cut"
type Answer = "user" | "bot" | "null" | "error"

/** Each caller gets the item at the place of its key, equal keys are asked for once, and one error is of one item. */
export const ordered = (second: Key, third: Key, answer: Answer, problem: Problem, isRateLimited: boolean) => {
  const keys = ["a", second, third] as const
  const { exit, requests } = run(
    ({ variables }) => {
      const { ids } = variables as { readonly ids: ReadonlyArray<string> }
      const nodes = ids.map((id) =>
        id !== "a" || answer === "user"
          ? { __typename: "User", id }
          : answer === "bot"
          ? { __typename: "Bot", id }
          : null
      )
      const errors = [
        ...(answer === "error" ? [{ message: "a", path: ["list", "nodes", ids.indexOf("a")] }] : []),
        ...(isRateLimited ? [{ message: "slow", path: ["list"] }] : [])
      ]
      return {
        body: {
          data: {
            list: {
              pageInfo: { hasNextPage: problem === "cut" },
              nodes: problem === "null list"
                ? null
                : problem === "short"
                ? nodes.slice(1)
                : problem === "more"
                ? [...nodes, null]
                : nodes
            }
          },
          errors
        }
      }
    },
    (client) =>
      resolveAll(
        keys,
        GraphQLResolver.request(GraphQLResolver.ordered(client.Nodes, {
          variables: (ids: ReadonlyArray<Key>) => ({ ids }),
          path: ["list", "nodes"],
          typename: "User"
        }))
      )
  )
  check(requests.length === 1, `${requests.length} requests`)
  const { ids } = requests[0].variables as { readonly ids: ReadonlyArray<string> }
  check(ids.length === new Set(keys).size && keys.every((key) => ids.includes(key)), `asks for ${ids}`)
  const expected = keys.map((key) => {
    if (isRateLimited) return "ResponseError"
    if (problem === "null list") return answer === "error" ? "ResponseError" : "missing"
    if (problem !== "nothing") return "DecodeError"
    return key !== "a" || answer === "user" ? key : answer === "error" ? "ResponseError" : "missing"
  })
  check(String(Exit.isSuccess(exit) ? exit.value : exit) === String(expected), `${exit}, not ${expected}`)
}

/** Each caller gets the item with its key, wherever it is in the list, or none. */
export const findsById = (second: Key, third: Key, first: Key | "null" | "d", last: Key | "bot", isCut: boolean) => {
  const keys = ["a", second, third] as const
  const { exit, requests } = run(
    () => ({
      body: {
        data: {
          list: {
            pageInfo: { hasNextPage: isCut },
            nodes: [
              first === "null" ? null : { __typename: "User", id: first },
              last === "bot" ? { __typename: "Bot", id: "a" } : { __typename: "User", id: last }
            ]
          }
        }
      }
    }),
    (client) =>
      resolveAll(
        keys,
        GraphQLResolver.request(GraphQLResolver.findById(client.Nodes, {
          variables: (ids: ReadonlyArray<string>) => ({ ids }),
          key: (item) => item.id,
          path: ["list", "nodes"],
          typename: "User"
        }))
      )
  )
  check(requests.length === 1, `${requests.length} requests`)
  const expected = keys.map((key) => isCut ? "DecodeError" : key === first || key === last ? key : "missing")
  check(String(Exit.isSuccess(exit) ? exit.value : exit) === String(expected), `${exit}, not ${expected}`)
}

/** One document answers several calls: each gets its own field and its own errors, or an error that is of no call. */
export const aliased = (second: Key, third: Key, failed: "no" | "a" | "all" | "wrong", hasData: boolean) => {
  const keys = ["a", second, third] as const
  const count = new Set(keys).size
  const { exit, requests } = run(
    ({ variables }) => {
      const entries = Object.entries(variables as Record<string, string>)
      const failing = entries.find(([, id]) => id === "a")![0].replace("id", "user")
      return {
        body: {
          data: hasData
            ? Object.fromEntries(entries.map(([name, id]) => [
              name.replace("id", "user"),
              { id: failed === "wrong" && id === "a" ? 1 : id }
            ]))
            : null,
          errors: failed === "a"
            ? [{ message: "a", path: [failing, "id"] }]
            : failed === "all"
            ? [{ message: "all" }]
            : []
        }
      }
    },
    (client) => {
      const get = GraphQLResolver.request(GraphQLResolver.aliased(client.User))
      return resolveAll(keys, (id) => Effect.map(get({ id }), ({ user }) => user))
    }
  )
  check(requests.length === 1, `${requests.length} requests`)
  const { query, variables } = requests[0]
  const names = Object.keys(variables as object)
  check(names.length === count, `asks for ${names}`)
  for (const name of names) {
    check(query.includes(`$${name}:ID!`) && query.includes(`${name.replace("id", "user")}:user(id:$${name})`), query)
  }
  const expected = keys.map((key) => {
    if (failed === "all" || (failed === "a" && !hasData)) return "ResponseError"
    if (!hasData) return "DecodeError"
    return key !== "a" || failed === "no" ? key : failed === "a" ? "ResponseError" : "DecodeError"
  })
  check(String(Exit.isSuccess(exit) ? exit.value : exit) === String(expected), `${exit}, not ${expected}`)
}

/** Data comes only from a good response: an error, a status or no data at all fails the call. */
export const isStrict = (
  status: 199 | 200 | 299 | 300 | 500 | undefined,
  data: "right" | "wrong" | "null" | "none",
  hasErrors: boolean,
  isPartial: boolean
) => {
  const body = {
    ...(data === "none" ? {} : { data: data === "null" ? null : { user: { id: data === "right" ? "a" : 1 } } }),
    ...(hasErrors ? { errors: [{ message: "a" }] } : {})
  }
  const { exit } = run(
    () => status === undefined ? { body } : { body, status },
    (client) =>
      isPartial
        ? Effect.map(
          client.User({ id: "a" }, { partial: true }),
          ({ data, errors }) => `${data.user.id}${errors.length}`
        )
        : Effect.map(client.User({ id: "a" }), ({ user }) => user.id)
  )
  const name = Exit.isSuccess(exit) ? exit.value : (Cause.squash(exit.cause) as GraphQLClientError).reason._tag
  const isOk = status === undefined || status === 200 || status === 299
  const hasData = data === "right" || data === "wrong"
  const expected = isOk && hasData && (isPartial || !hasErrors)
    ? data === "wrong" ? "DecodeError" : isPartial ? `a${hasErrors ? 1 : 0}` : "a"
    : hasErrors
    ? "ResponseError"
    : isOk
    ? "DecodeError"
    : "TransportError"
  check(name === expected, `${name}, not ${expected}`)
}

type Page = "end" | "a" | "b" | "null cursor" | "null"

/** Pages follow the cursors, and stop at the end or with an error. A longer loop of cursors goes on for ever. */
export const pages = (first: Page, afterA: Page, afterB: Page) => {
  if (afterA === "b" && afterB === "a") return
  const next = { a: afterA, b: afterB }
  const pageOf = (page: Page) =>
    page === "null"
      ? null
      : { pageInfo: { hasNextPage: page !== "end", endCursor: page === "a" || page === "b" ? page : null } }
  const got: Array<string | null> = []
  const { exit, requests } = run(
    ({ variables }) => {
      const { after } = variables as { readonly after?: "a" | "b" }
      return { body: { data: { all: pageOf(after === undefined ? first : next[after]) } } }
    },
    (client) =>
      GraphQLClient.pages(client.Pages, { variables: {}, connection: ({ all }) => all }).pipe(
        Stream.runForEach(({ pageInfo }) => Effect.sync(() => got.push(pageInfo.endCursor)))
      )
  )
  const cursors: Array<string | null> = []
  let page = first
  let after: "a" | "b" | undefined = undefined as "a" | "b" | undefined
  while ((page === "a" || page === "b") && page !== after) {
    cursors.push(page)
    after = page
    page = next[page]
  }
  if (page === "end") cursors.push(null)
  check(String(got) === String(cursors) && got.length === cursors.length, `pages ${got}, not ${cursors}`)
  check(requests.length === cursors.length + (page === "end" ? 0 : 1), `${requests.length} requests`)
  const isRight = page === "end" || (page === "null" && after === undefined)
  check(Exit.isSuccess(exit) === isRight, `ends with ${page}`)
}
