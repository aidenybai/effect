// @mutant Codegen.ts :: if (scope.nested.has(name)) return => if (scope.taken.has(name)) return
// @mutant Codegen.ts :: if (current.taken.has(name)) { => if (current === scope && current.taken.has(name)) {
import * as Codegen from "effect/Codegen"
import { check } from "../../src/World.ts"

type ScopeName = "root" | "left" | "inner" | "right"
type Name = "item" | "item1" | "if"
const scopeNames: ReadonlyArray<ScopeName> = ["root", "left", "inner", "right"]
const paths: Record<ScopeName, ReadonlyArray<ScopeName>> = {
  root: ["root"],
  left: ["root", "left"],
  inner: ["root", "left", "inner"],
  right: ["root", "right"]
}

const module = new Codegen.Module()
const left = module.scope()
const scopes: Record<ScopeName, Codegen.Scope | undefined> = {
  root: undefined,
  left,
  inner: module.scope(left),
  right: module.scope()
}

let taken: Record<ScopeName, ReadonlyArray<string>> = { root: [], left: [], inner: [], right: [] }

const isInside = (scope: ScopeName, other: ScopeName) => scope !== other && paths[scope].includes(other)
const nested = (scope: ScopeName) =>
  scopeNames.filter((other) => isInside(other, scope)).flatMap((other) => taken[other])
const isFree = (scope: ScopeName, name: string) =>
  name !== "if" &&
  scopeNames.every((other) =>
    !(other === scope || isInside(scope, other) || isInside(other, scope)) || !taken[other].includes(name)
  )
const use = (scope: ScopeName, name: string) => {
  taken = { ...taken, [scope]: [...taken[scope], name].sort() }
}

/** An exact name is refused when it is in use, reserved, or would hide another one. */
export const declareExactly = (scope: ScopeName, name: Name) => {
  let binding: Codegen.DeclarationBinding | undefined
  try {
    binding = module.declare(name, { exact: true, scope: scopes[scope] })
  } catch {}
  check((binding !== undefined) === isFree(scope, name), `${name} in ${scope}`)
  if (binding === undefined) return
  check(binding.name === name, "the exact name")
  use(scope, name)
}

/** Another name gets a number when it isn't free. */
export const declare = (scope: ScopeName) => {
  const expected = ["item", "item1"].find((name) => isFree(scope, name))
  if (expected === undefined) return
  const binding = module.declare("item", { scope: scopes[scope] })
  check(binding.name === expected, "the first name that is free")
  use(scope, expected)
}

const byScope = (names: (scope: ScopeName) => ReadonlyArray<string>) =>
  new Map(scopeNames.map((scope) => [new Set(paths[scope]), new Set(names(scope))]))

/** @refines ./Names.tla */
export const refinesNames = () => ({ taken: byScope((scope) => taken[scope]), nested: byScope(nested) })
