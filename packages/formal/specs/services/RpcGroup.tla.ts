// @heap 10000
// @mutant rpc/RpcGroup.ts :: requests.delete(tag) => requests.has(tag)
// @mutant rpc/RpcGroup.ts :: requests.set(newRpc._tag, newRpc) => requests.set(rpc._tag, newRpc)
import * as Context from "effect/Context"
import * as Option from "effect/Option"
import * as Rpc from "effect/rpc/Rpc"
import * as RpcGroup from "effect/rpc/RpcGroup"
import * as RpcSchema from "effect/rpc/RpcSchema"
import * as Schema from "effect/Schema"
import { check } from "../../src/World.ts"

Math.random = () => 0.5

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

type Tag = "a" | "b" | "c"
const tags = ["a", "b", "c"] as const
const Note = Context.Service<string>("Note")

/** Each request knows the group it came from. */
const make = (from: string, ...names: ReadonlyArray<Tag>) =>
  RpcGroup.make(...names.map((name) => Rpc.make(name).annotate(Note, from))).annotate(
    Note,
    from
  ) as unknown as RpcGroup.RpcGroup<
    Rpc.Any
  >

const origin = (group: RpcGroup.RpcGroup<Rpc.Any>, tag: string) => {
  const rpc = group.requests.get(tag) as unknown as { readonly annotations: Context.Context<never> } | undefined
  return rpc === undefined ? undefined : Option.getOrUndefined(Context.getOption(rpc.annotations, Note))
}

/** A group is a map from tags to requests, and the last group wins. */
export const mergeIsLastWins = (a: Tag, b: Tag, c: Tag, d: Tag) => {
  const left = make("left", a, b)
  const right = make("right", c, d)
  const merged = left.merge(right)
  for (const tag of tags) {
    check(origin(merged, tag) === (origin(right, tag) ?? origin(left, tag)), `merge has the wrong ${tag}`)
  }
  check(Context.get(merged.annotations as Context.Context<string>, Note) === "right", "the annotations of the group")
  check(left.requests.size === new Set([a, b]).size, "merge changed its input")
}

export const mergeIsAssociative = (a: Tag, b: Tag, c: Tag) => {
  const [x, y, z] = [make("x", a), make("y", b), make("z", c)]
  const left = x.merge(y).merge(z)
  const right = x.merge(y.merge(z))
  const both = x.merge(y, z)
  for (const tag of tags) {
    check(origin(left, tag) === origin(right, tag) && origin(both, tag) === origin(left, tag), tag)
  }
}

export const omitRemoves = (a: Tag, b: Tag, omitted: Tag) => {
  const group = make("group", a, b)
  const rest = group.omit(omitted as never)
  for (const tag of tags) {
    check(rest.requests.has(tag) === (tag !== omitted && group.requests.has(tag)), `omit and ${tag}`)
  }
}

export const prefixRenames = (a: Tag, b: Tag, prefix: "" | "a" | "x.") => {
  const group = make("group", a, b)
  const renamed = group.prefix(prefix)
  check(renamed.requests.size === group.requests.size, "prefix lost a request")
  for (const [tag, rpc] of renamed.requests) {
    check(tag === (rpc as Rpc.Any)._tag, "a request under another name")
    check(tag.startsWith(prefix) && group.requests.has(tag.slice(prefix.length)), `the name ${tag}`)
  }
}

/** The annotations of a request win over the ones for the whole group. */
export const requestAnnotationsWin = (hasOwn: boolean) => {
  const rpc = hasOwn ? Rpc.make("a").annotate(Note, "own") : Rpc.make("a")
  const group = RpcGroup.make(rpc).annotateRpcs(Note, "group")
  check(origin(group as unknown as RpcGroup.RpcGroup<Rpc.Any>, "a") === (hasOwn ? "own" : "group"), "annotateRpcs")
}

export const streamsAreRecognised = (isStream: boolean) => {
  const rpc = Rpc.make("a", { success: Schema.String, error: Schema.Number, stream: isStream })
  check(RpcSchema.isStreamSchema(rpc.successSchema as never) === isStream, "isStreamSchema")
  const schemas = RpcSchema.getStreamSchemas(rpc.successSchema as never)
  check(Option.isSome(schemas) === isStream, "getStreamSchemas")
  if (Option.isSome(schemas)) {
    check(
      (schemas.value.success as unknown) === Schema.String && (schemas.value.error as unknown) === Schema.Number,
      ""
    )
  }
}
