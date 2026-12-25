// @mutant Context.ts :: const cacheRoot = fiberCachedKeys.has(key) ? undefined : impl.cacheRoot => const cacheRoot = impl.cacheRoot
// @mutant Context.ts :: if (fiberCachedKeys.has(key)) cacheRoot = undefined => if (key === "") cacheRoot = undefined
// @mutant Context.ts :: if (impl.depth >= impl.maxDepth) { => if (impl.depth > impl.maxDepth) {
// @mutant Context.ts :: self.base = self.mapUnsafe => self.base = new Map(self.base)
// @mutant Context.ts :: if (entries.size > impl.maxDepth || impl.base.has(key)) { => if (entries.size > impl.maxDepth) {
// @mutant Context.ts :: const copy = { key: node.key, value: node.value, parent: replaced } => const copy = { key: node.key, value, parent: replaced }
import * as Context from "effect/Context"
import { check } from "../../src/World.ts"

type Name = "db" | "log" | "span"
type Service = "old" | "new"
type Services = Record<Name, Service | "none">
const names: ReadonlyArray<Name> = ["db", "log", "span"]
const options = { maxDepth: 2 }
const keys = {
  db: Context.Service<Service>("db"),
  log: Context.Service<Service>("log"),
  span: Context.Service<Service>("span", { fiberCached: true })
}

interface Layer {
  readonly key: Name
  readonly value: Service
  readonly parent: Layer | undefined
}
interface Internals {
  readonly base: ReadonlyMap<string, Service>
  readonly overlay: Layer | undefined
  readonly depth: number
  readonly baseHits: number
}
const none: Services = { db: "none", log: "none", span: "none" }

/** Reads the fields, as a read by the public API can change them. */
const look = (self: Context.Context<never>) => {
  const { base, baseHits, depth, overlay } = self as unknown as Internals
  const below = { ...none }
  for (const name of names) below[name] = base.get(name) ?? "none"
  const added = { ...none }
  let count = 0
  for (let layer = overlay; layer !== undefined; layer = layer.parent) {
    check(added[layer.key] === "none", "a key is added once")
    added[layer.key] = layer.value
    count++
  }
  check(depth === count, "depth counts the services that were added")
  return { base: below, added, hits: overlay === undefined ? 0 : baseHits }
}
const contentOf = (self: Context.Context<never>): Services => {
  const { added, base } = look(self)
  const content = { ...none }
  for (const name of names) content[name] = added[name] === "none" ? base[name] : added[name]
  return content
}
const isSame = (self: Services, that: Services) => names.every((name) => self[name] === that[name])

let context: Context.Context<never> = Context.makeUnsafe(new Map([["db", "old"]]), options)
let model: Services = { db: "old", log: "none", span: "none" }
/** What a fiber cached for the token of the context */
let memo: Service | "none" = "none"

const become = (next: Context.Context<never>, content: Services) => {
  check(isSame(contentOf(context), model), "the context before doesn't change")
  model = content
  if (!Context.hasSameCache(context, next)) memo = contentOf(next).span
  context = next
}

export const add = (name: Name, service: Service) => {
  if (name !== "db" && service === "new") return
  become(Context.add(context, keys[name], service) as Context.Context<never>, { ...model, [name]: service })
}

export const read = (name: Name) => {
  check((Context.getOrUndefined(context, keys[name]) ?? "none") === model[name], "a read gives the last service")
}

export const omit = (name: Name) => {
  become(Context.omit(keys[name])(context) as Context.Context<never>, { ...model, [name]: "none" })
}

export const merge = (others: "" | "db" | "log" | "span" | "db log" | "db log span") => {
  const map = new Map<string, Service>()
  const content = { ...model }
  for (const name of names) {
    if (!others.includes(name)) continue
    const service = name === "db" ? "new" : "old"
    map.set(name, service)
    content[name] = service
  }
  become(Context.merge(context, Context.makeUnsafe<never>(map, options)), content)
}

/** @refines ./Contexts.tla */
export const refinesContexts = () => ({ ...look(context), model, memo: { span: memo } })
